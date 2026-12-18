//! Reviewed business propositions, downstream of the existing domain seal.
use super::{bad, changed, command, sha256, Contract, Kernel, LIB};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::Command,
};
mod format;
use format::{digest, json, Claim, Lock, FORMAT};

const INSPECTOR: &str = include_str!("../lean/IsoRust/ClaimManifest.lean");
const MODULE: &str = "IsoRust.ClaimManifest";
const RUNNER: &str = "import IsoRust.ClaimManifest\nimport DomainSeal\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\nrun_cmd IsoRust.ClaimManifest.review\n";
const ACCEPT: &str = "ISORUST_ACCEPT_CLAIMS";
const PRIMITIVES: &str = include_str!("../primitives/audited.sha256");

pub(super) fn implementation_id() -> String {
    digest(&[
        INSPECTOR,
        RUNNER,
        include_str!("claim_lock.rs"),
        include_str!("claim_lock/format.rs"),
        include_str!("registration.rs"),
    ])
}

pub(super) fn prepare_inspector(k: &mut Kernel) -> io::Result<()> {
    changed(
        &k.root.join("IsoRust/ClaimManifest.lean"),
        INSPECTOR.as_bytes(),
    )?;
    k.unit(MODULE, &[], false)
}

pub(super) fn track(contract: Option<&Contract<'_>>, lock: Option<&Path>) {
    if let Some(path) = lock {
        println!("cargo:rerun-if-changed={}", path.display());
        println!("cargo:rerun-if-env-changed={ACCEPT}");
    } else if contract.is_some() {
        println!(
            "cargo:warning=IsoRust registered claims are not pinned (no claim lock configured)"
        );
    }
}

fn file_digest(path: &Path) -> io::Result<String> {
    fs::read(path).map(|b| sha256(&b))
}

fn modules(
    root: &Path,
    dir: &Path,
    ancestors: &mut BTreeSet<PathBuf>,
    found: &mut BTreeMap<String, PathBuf>,
) -> io::Result<()> {
    let canonical = fs::canonicalize(dir)?;
    if !ancestors.insert(canonical.clone()) {
        return Err(bad(format!(
            "cycle in Lean module search directory {}",
            dir.display()
        )));
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let p = entry.path();
        if p.is_dir() {
            modules(root, &p, ancestors, found)?;
        } else if p.extension().is_some_and(|e| e == "olean") {
            let stem = p.strip_prefix(root).unwrap().with_extension("");
            let name = stem
                .components()
                .map(|c| c.as_os_str().to_string_lossy())
                .collect::<Vec<_>>()
                .join(".");
            found.insert(name, p);
        }
    }
    ancestors.remove(&canonical);
    Ok(())
}

fn module_family(path: &Path) -> io::Result<Vec<String>> {
    ["olean", "olean.private", "olean.server", "ir"]
        .iter()
        .map(|ext| {
            let p = path.with_extension(ext);
            match file_digest(&p) {
                Ok(value) => Ok(value),
                Err(e) if e.kind() == io::ErrorKind::NotFound => Ok("absent".into()),
                Err(e) => Err(e),
            }
        })
        .collect()
}

/// Single input contract for the DomainContract cache and any future shared review cache.
/// Lock acceptance is rechecked separately on every invocation, even on a review cache hit.
pub(super) struct Inputs {
    declared: Vec<(PathBuf, String)>,
    local: BTreeMap<String, PathBuf>,
    external: BTreeMap<String, Vec<String>>,
    source_objects: String,
}

impl Inputs {
    // Kernel::unit has just verified (or published) this receipt under the OUT_DIR lock.
    // Its first line is the input key. The rest identifies the actual imported object family.
    pub fn checked_object(k: &Kernel, module: &str) -> io::Result<String> {
        let stem = k.root.join(module.replace('.', "/"));
        let receipt = fs::read_to_string(stem.with_extension("receipt"))?;
        Ok(digest(&[module, &receipt]))
    }

    fn checked_objects(k: &Kernel) -> io::Result<String> {
        let identities = k
            .keys
            .keys()
            .map(|m| Self::checked_object(k, m))
            .collect::<io::Result<Vec<_>>>()?;
        Ok(digest(
            &identities.iter().map(String::as_str).collect::<Vec<_>>(),
        ))
    }

    pub fn read(
        k: &Kernel,
        c: &Contract<'_>,
        registered: &[super::ProofModule],
    ) -> io::Result<Self> {
        let declared = c
            .inputs
            .iter()
            .map(|p| Ok((p.to_path_buf(), file_digest(p)?)))
            .collect::<io::Result<_>>()?;
        let mut local = BTreeMap::new();
        modules(&k.root, &k.root, &mut BTreeSet::new(), &mut local)?;
        let mut external = BTreeMap::new();
        for (n, p) in &local {
            if !k.keys.contains_key(n)
                && !registered.iter().any(|m| m.name == *n)
                && !matches!(n.as_str(), MODULE | "DomainContract" | "DomainSeal")
            {
                external.insert(n.clone(), module_family(p)?);
            }
        }
        Ok(Self {
            declared,
            local,
            external,
            source_objects: Self::checked_objects(k)?,
        })
    }

    pub fn domain_key(&self) -> String {
        let mut fields = vec![
            "claim-domain-inputs-v1".to_string(),
            self.source_objects.clone(),
        ];
        for (p, h) in &self.declared {
            fields.push(sha256(p.as_os_str().as_encoded_bytes()));
            fields.push(h.clone());
        }
        for (n, hashes) in &self.external {
            fields.push(n.clone());
            fields.extend(hashes.iter().cloned());
        }
        digest(&fields.iter().map(String::as_str).collect::<Vec<_>>())
    }

    /// Bind every prepared module and the domain to the same original seal and captured inputs.
    pub fn prepared_key(&self, k: &Kernel, source: &str, previous: &[String]) -> String {
        let external = self.domain_key();
        let mut fields = vec!["registered-domain-v1", &external, &k.keys["Seal"], source];
        fields.extend(previous.iter().map(String::as_str));
        digest(&fields)
    }

    fn review_key(
        &self,
        k: &Kernel,
        names: &str,
        source: &str,
        locals: &str,
        rustc: &str,
    ) -> io::Result<String> {
        let objects = Self::checked_objects(k)?;
        Ok(digest(&[
            FORMAT,
            &k.version,
            &k.keys["Seal"],
            &k.keys["DomainContract"],
            &k.keys["DomainSeal"],
            &k.keys[MODULE],
            &objects,
            RUNNER,
            &implementation_id(),
            names,
            source,
            locals,
            &self.domain_key(),
            PRIMITIVES.trim(),
            rustc,
        ]))
    }

    pub fn review(
        &self,
        k: &mut Kernel,
        claims: &[&str],
        source: &str,
        lock: Option<&Path>,
        out: &Path,
    ) -> io::Result<()> {
        let names: BTreeSet<_> = claims.iter().copied().collect();
        if names.len() != claims.len() && lock.is_some() {
            return Err(bad("duplicate registered claim"));
        }
        let rustc = command(
            Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into())).arg("-vV"),
        )?;
        let dir = self.extract(k, &names, source, &rustc)?;
        self.check_imports(&dir, lock.is_some(), true)?;
        let version = lean_version(k)?;
        self.publish(names, &dir, version, rustc.trim(), source, lock, out)
    }

    fn extract(
        &self,
        k: &mut Kernel,
        names: &BTreeSet<&str>,
        source: &str,
        rustc: &str,
    ) -> io::Result<PathBuf> {
        let locals = self.local_names(k);
        let sorted = names.iter().copied().collect::<Vec<_>>().join("\n");
        let key = self.review_key(k, &sorted, source, &locals, rustc)?;
        let dir = inspection_inputs(&k.root, &locals, &sorted, source)?;
        let receipt = dir.join("review.receipt");
        let result_hash = || -> io::Result<String> {
            let mut parts = vec![key.clone(), file_digest(&dir.join("imported"))?];
            for n in names {
                for ext in ["rows", "txt", "json"] {
                    parts.push(file_digest(&dir.join(format!("{n}.{ext}")))?);
                }
            }
            Ok(digest(
                &parts.iter().map(String::as_str).collect::<Vec<_>>(),
            ))
        };
        if !fs::read_to_string(&receipt)
            .ok()
            .zip(result_hash().ok())
            .is_some_and(|(a, b)| a == b)
        {
            run_inspector(k, &k.root)?;
            changed(&receipt, result_hash()?.as_bytes())?;
        }
        Ok(dir)
    }

    fn local_names(&self, k: &Kernel) -> String {
        self.local
            .keys()
            .chain(k.keys.keys())
            .map(String::as_str)
            .chain(["DomainContract", "DomainSeal", MODULE])
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>()
            .join("\n")
    }

    pub(super) fn edit_input_key(&self) -> String {
        let mut fields = self
            .declared
            .iter()
            .map(|(_, h)| h.as_str())
            .collect::<Vec<_>>();
        for (n, hashes) in &self.external {
            fields.push(n);
            fields.extend(hashes.iter().map(String::as_str));
        }
        digest(&fields)
    }

    pub(super) fn stage_edit(&self, k: &Kernel, work: &Path) -> io::Result<()> {
        // Only prepared modules and external imports enter the search path.
        // In particular a previous Cargo DomainContract/DomainSeal cannot be imported.
        for name in k.keys.keys().chain(self.external.keys()) {
            let stem = work.join(name.replace('.', "/"));
            fs::create_dir_all(stem.parent().unwrap())?;
            let src = k.root.join(name.replace('.', "/"));
            for ext in super::cache::EXTENSIONS {
                let path = src.with_extension(ext);
                if path.is_file() {
                    fs::copy(path, stem.with_extension(ext))?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn compare_edit(
        &self,
        k: &Kernel,
        work: &Path,
        names: &[String],
        source: &str,
        lock: &Path,
    ) -> io::Result<()> {
        let sorted = names.iter().map(String::as_str).collect::<BTreeSet<_>>();
        if sorted.len() != names.len() {
            return Err(bad("duplicate registered claim"));
        }
        let dir = inspection_inputs(work, &self.local_names(k), &names.join("\n"), source)?;
        run_inspector(k, work)?;
        self.check_imports(&dir, true, false)?;
        let candidate = candidate_lock(&sorted, &dir, lean_version(k)?, true)?;
        enforce(lock, &candidate, false)
    }

    fn check_imports(&self, dir: &Path, strict: bool, track: bool) -> io::Result<()> {
        let imports = fs::read_to_string(dir.join("imported"))?;
        for n in imports.lines().filter(|n| self.external.contains_key(*n)) {
            let path = &self.local[n];
            let absolute = fs::canonicalize(path)?;
            if strict
                && !self
                    .declared
                    .iter()
                    .any(|(p, _)| fs::canonicalize(p).ok().as_ref() == Some(&absolute))
            {
                return Err(bad(format!(
                    "declare imported Lean object {n} in Contract.inputs: {}",
                    path.display()
                )));
            }
            if track && env::var_os("OUT_DIR").is_some() {
                for ext in ["olean", "olean.private", "olean.server", "ir"] {
                    let file = path.with_extension(ext);
                    println!("cargo:rerun-if-changed={}", file.display());
                }
            }
        }
        Ok(())
    }

    fn publish(
        &self,
        names: BTreeSet<&str>,
        dir: &Path,
        version: &str,
        rustc: &str,
        source: &str,
        lock: Option<&Path>,
        out: &Path,
    ) -> io::Result<()> {
        let candidate = candidate_lock(&names, dir, version, lock.is_some())?;
        let mut records = Vec::new();
        let sdk_sources = LIB
            .iter()
            .flat_map(|(module, text)| [*module, *text])
            .collect::<Vec<_>>();
        let sdk_sha = digest(&sdk_sources);
        let inputs = self
            .declared
            .iter()
            .map(|(path, h)| {
                format!(
                    "{{\"path\":{},\"sha256\":{}}}",
                    json(&path.to_string_lossy()),
                    json(h)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let mode = if lock.is_some() { "locked" } else { "unlocked" };
        let mut human = format!("IsoRust claim manifest ({mode})\nLean  {version}\nrustc  {rustc}\nsource SHA-256  {source}\nSDK Lean library SHA-256  {sdk_sha}\nSDK audited primitives SHA-256  {}\n", PRIMITIVES.trim());
        for (p, h) in &self.declared {
            human.push_str(&format!("input  {}  {h}\n", p.display()));
        }
        for name in names {
            let read = |ext: &str| fs::read_to_string(dir.join(format!("{name}.{ext}")));
            let fp = candidate.fingerprint(name);
            records.push(format!(
                "{{\"fingerprint\":{fp_json},\"claim\":{record}}}",
                fp_json = json(&fp),
                record = read("json")?
            ));
            human.push_str(&format!("\n{}  fingerprint  {fp}\n", read("txt")?));
        }
        let serialized = candidate.render();
        changed(&out.join("claims.candidate.lock"), serialized.as_bytes())?;
        if let Some(path) = lock {
            enforce(path, &candidate, true)?;
        }
        let machine = format!("{{\n\"schema\":1,\n\"lean\":{},\n\"rustc\":{},\n\"source_sha256\":{},\n\"sdk_lean_library_sha256\":\"{sdk_sha}\",\n\"sdk_audited_primitives_sha256\":{},\n\"inputs\":[{inputs}],\n\"locked\":{},\n\"claims\":[\n{}\n]\n}}\n",
            json(version), json(rustc), json(source), json(PRIMITIVES.trim()),
            lock.is_some(), records.join(",\n"));
        changed(&out.join("claims.json"), machine.as_bytes())?;
        changed(&out.join("claims.txt"), human.as_bytes())
    }
}

fn inspection_inputs(root: &Path, locals: &str, names: &str, source: &str) -> io::Result<PathBuf> {
    let dir = root.join("claim-review");
    let sdk = LIB.iter().map(|(n, _)| *n).collect::<Vec<_>>().join("\n");
    for (file, data) in [
        ("local-modules", locals),
        ("sdk-modules", &sdk),
        ("names", names),
        ("snapshot", source),
    ] {
        changed(&dir.join(file), data.as_bytes())?;
    }
    Ok(dir)
}

fn run_inspector(k: &Kernel, root: &Path) -> io::Result<()> {
    let runner = root.join("ClaimReview.lean");
    changed(&runner, RUNNER.as_bytes())?;
    command(
        k.cmd(&k.lean)
            .current_dir(root)
            .env("LEAN_PATH", root)
            .arg(runner),
    )
    .map_err(|e| bad(format!("claim inspection failed\n{e}")))?;
    Ok(())
}

fn lean_version(k: &Kernel) -> io::Result<&str> {
    k.version
        .lines()
        .next()
        .ok_or_else(|| bad("missing Lean version"))
}

fn candidate_lock(
    names: &BTreeSet<&str>,
    dir: &Path,
    version: &str,
    strict: bool,
) -> io::Result<Lock> {
    let mut result = Lock {
        header: format::header(version),
        claims: BTreeMap::new(),
    };
    for &name in names {
        let claim = Claim::from_inspector(&fs::read_to_string(dir.join(format!("{name}.rows")))?)?;
        if let (true, Some(key)) = (strict, claim.unresolved()) {
            return Err(bad(format!("unresolved claim dependency in {name}: {key}")));
        }
        result.claims.insert(name.into(), claim);
    }
    Ok(result)
}

fn absolute_lock(path: &Path) -> io::Result<PathBuf> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = path
        .file_name()
        .ok_or_else(|| bad("expected a claim lock file path"))?;
    Ok(fs::canonicalize(parent)?.join(name))
}

fn enforce(path: &Path, current: &Lock, allow_accept: bool) -> io::Result<()> {
    let path = absolute_lock(path)?;
    let accepting = allow_accept
        && env::var_os(ACCEPT)
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
            .and_then(|p| absolute_lock(&p).ok())
            .as_ref()
            == Some(&path);
    let diagnostic = match fs::read_to_string(&path) {
        Ok(old) => {
            let diff = Lock::parse(&old)?.difference(current)?;
            if diff.is_empty() {
                return Ok(());
            }
            format!("claim lock mismatch at {}\n{diff}", path.display())
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            format!("missing required claim lock {}", path.display())
        }
        Err(e) => return Err(e),
    };
    if !accepting {
        return Err(bad(format!(
            "{diagnostic}\nTo accept, set {ACCEPT} to the absolute lock path for one cargo build."
        )));
    }
    // Different Cargo target directories have independent gate locks. Unique staging files
    // keep simultaneous explicit adoptions atomic. Only this durable write is synced.
    let mut attempt = 0u64;
    let (stage, mut f) = loop {
        let mut stage = path.clone().into_os_string();
        stage.push(format!(".{}.{attempt}.writing", std::process::id()));
        let stage = PathBuf::from(stage);
        match fs::File::create_new(&stage) {
            Ok(f) => break (stage, f),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => attempt += 1,
            Err(e) => return Err(e),
        }
    };
    let publish = (|| {
        f.write_all(current.render().as_bytes())?;
        f.sync_all()?;
        drop(f);
        fs::rename(&stage, &path)?;
        #[cfg(unix)]
        fs::File::open(path.parent().unwrap())?.sync_all()?;
        Ok(())
    })();
    if publish.is_err() {
        let _ = fs::remove_file(stage);
    }
    publish
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn a_different_verified_object_invalidates_review_under_the_same_input_key() -> io::Result<()> {
        let id = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root = env::temp_dir().join(format!("isorust-review-key-{}-{id}", std::process::id()));
        fs::create_dir(&root)?;
        fs::create_dir(root.join("IsoRust"))?;
        let mut k = Kernel {
            root: root.clone(),
            lean: PathBuf::new(),
            version: "test Lean".into(),
            library_cache: super::super::cache::LibraryCache::new(&std::env::current_exe()?)?,
            keys: BTreeMap::new(),
            edges: BTreeMap::new(),
            checked: Vec::new(),
            reused: Vec::new(),
        };
        for name in ["Seal", "DomainContract", "DomainSeal", MODULE] {
            k.keys.insert(name.into(), "same-input-key".into());
            fs::write(
                root.join(name.replace('.', "/")).with_extension("receipt"),
                format!("same-input-key\nolean {}", sha256(b"first object")),
            )?;
        }
        let inputs = Inputs {
            declared: vec![],
            local: BTreeMap::new(),
            external: BTreeMap::new(),
            source_objects: "same source objects".into(),
        };
        let key = || inputs.review_key(&k, "Rule.claim", "source", "modules", "rustc");
        let before = key()?;
        fs::write(
            root.join("DomainContract.receipt"),
            format!("same-input-key\nolean {}", sha256(b"second object")),
        )?;
        let after = key()?;
        fs::remove_dir_all(root)?;
        assert_ne!(before, after);
        Ok(())
    }
}
