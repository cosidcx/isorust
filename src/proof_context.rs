//! Locate a prepared source seal without running Cargo on the edit/check path.
use super::{
    bad, cache, changed, claim_lock, command, diagnostics, sha256, verify_log, Contract, Kernel,
    Registration,
};
use std::{
    env, fs, io,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};

const MARKER: &str = "source-context";
const REFRESH: &str =
    "refresh the source context with the package build or 'isorust check SOURCE OUTPUT'";

pub(super) fn source_id(source: &Path) -> io::Result<String> {
    Ok(sha256(
        fs::canonicalize(source)?.as_os_str().as_encoded_bytes(),
    ))
}

pub(super) fn invalidate(out: &Path) -> io::Result<()> {
    match fs::remove_file(out.join(MARKER)) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

fn tool_id(k: &Kernel) -> String {
    let mut inputs = vec![
        k.version.clone(),
        k.library_cache.identity.clone(),
        sha256(include_bytes!("proof_context.rs")),
        claim_lock::implementation_id(),
        sha256(super::DRIVER.as_bytes()),
    ];
    for (name, source) in super::LIB {
        inputs.push(format!("{name} {}", sha256(source.as_bytes())));
    }
    sha256(inputs.join("\n").as_bytes())
}

pub(super) struct Plan<'a> {
    id: &'a str,
    source: &'a str,
    names: &'a [&'a str],
    registration: &'a Registration<'a>,
    pub audit: String,
}

impl<'a> Plan<'a> {
    pub fn new(
        id: &'a str,
        source: &'a str,
        registration: &'a Registration<'a>,
        names: &'a [&'a str],
        audit: String,
    ) -> Self {
        Self {
            id,
            source,
            names,
            registration,
            audit,
        }
    }

    pub fn save(
        &self,
        out: &Path,
        k: &Kernel,
        cargo: bool,
        adapter_inputs: Option<String>,
    ) -> io::Result<()> {
        let mut header = format!(
            "isorust-context-3\n{}\n{}\n{}\n{}\n",
            self.id,
            self.source,
            tool_id(k),
            adapter_inputs.as_deref().unwrap_or("")
        );
        for (name, key) in &k.keys {
            header.push_str(&format!(
                "{name}\t{key}\t{}\n",
                claim_lock::Inputs::checked_object(k, name)?
            ));
        }
        let mut record = header.into_bytes();
        for s in [self.names.join("\n"), self.audit.clone()] {
            record.push(0);
            record.extend_from_slice(s.as_bytes());
        }
        record.push(0);
        if let Some(lock) = self.registration.claim_lock {
            record.extend_from_slice(path_bytes(&std::path::absolute(lock)?)?);
        }
        if let Some(c) = self.registration.contract {
            for input in c.inputs {
                record.push(0);
                record.extend_from_slice(path_bytes(&std::path::absolute(input)?)?);
            }
        }
        changed(&out.join(MARKER), &record)?;
        if cargo {
            if let Err(e) = register(out, self.id) {
                println!("cargo:warning=IsoRust proof context: {e}. Use the explicit output directory {}", out.display());
            }
        }
        Ok(())
    }
}

fn register(out: &Path, id: &str) -> io::Result<()> {
    let profile = out
        .ancestors()
        .nth(3)
        .ok_or_else(|| bad("invalid Cargo OUT_DIR"))?;
    // Cargo keeps its artifact lock in the real target profile, including --target-dir builds.
    let target_profile = if profile.join(".cargo-lock").is_file() {
        profile.to_owned()
    } else {
        let root = match env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
        {
            Some(root) => root,
            None => configured_target_dir()?,
        };
        let target = env::var_os("TARGET").ok_or_else(|| bad("missing Cargo TARGET"))?;
        let mut path = root;
        if profile.parent().and_then(Path::file_name) == Some(&target) {
            path.push(target);
        }
        path.push(
            profile
                .file_name()
                .ok_or_else(|| bad("invalid Cargo profile directory"))?,
        );
        if !path.join(".cargo-lock").is_file() {
            return Err(bad("could not identify the Cargo artifact directory; set CARGO_TARGET_DIR to its absolute path for a split build"));
        }
        path
    };
    let variant = sha256(out.as_os_str().as_encoded_bytes());
    let pointer = target_profile
        .join("isorust")
        .join(id)
        .join(variant)
        .with_extension("path");
    changed(&pointer, path_bytes(out)?)
}

fn path_bytes(path: &Path) -> io::Result<&[u8]> {
    #[cfg(unix)]
    let bytes = {
        use std::os::unix::ffi::OsStrExt;
        path.as_os_str().as_bytes()
    };
    #[cfg(not(unix))]
    let bytes = path
        .to_str()
        .ok_or_else(|| bad("non-Unicode context path"))?
        .as_bytes();
    if bytes.contains(&0) {
        return Err(bad("invalid NUL in source context path"));
    }
    Ok(bytes)
}

// Cargo has no build-script variable for a config-file target-dir with a separate build-dir.
// Query only in that case, offline and without resolving dependencies. The edit loop never does so.
fn configured_target_dir() -> io::Result<PathBuf> {
    let cargo = env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let data = command(Command::new(cargo).args([
        "metadata",
        "--offline",
        "--no-deps",
        "--format-version=1",
    ]))?;
    cargo_target(&data).ok_or_else(|| bad("Cargo did not report a target_directory"))
}

fn cargo_target(data: &str) -> Option<PathBuf> {
    let mut chars = data.chars();
    let mut depth = 0usize;
    while let Some(c) = chars.next() {
        match c {
            '{' | '[' => depth += 1,
            '}' | ']' => depth = depth.checked_sub(1)?,
            '"' => {
                let start = chars.as_str();
                loop {
                    match chars.next()? {
                        '\\' => {
                            chars.next()?;
                        }
                        '"' => break,
                        _ => {}
                    }
                }
                if depth != 1 || !start.starts_with("target_directory\"") {
                    continue;
                }
                let rest = chars
                    .as_str()
                    .trim_start()
                    .strip_prefix(':')?
                    .trim_start()
                    .strip_prefix('"')?;
                let mut string = rest.chars();
                let mut path = String::new();
                loop {
                    match string.next()? {
                        '"' => return Some(PathBuf::from(path)),
                        '\\' => path.push(match string.next()? {
                            '"' => '"',
                            '\\' => '\\',
                            '/' => '/',
                            'b' => '\x08',
                            'f' => '\x0c',
                            'n' => '\n',
                            'r' => '\r',
                            't' => '\t',
                            'u' => {
                                let word = string.by_ref().take(4).collect::<String>();
                                char::from_u32(u32::from_str_radix(&word, 16).ok()?)?
                            }
                            _ => return None,
                        }),
                        c => path.push(c),
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn stored_path(bytes: Vec<u8>) -> io::Result<PathBuf> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        Ok(std::ffi::OsString::from_vec(bytes).into())
    }
    #[cfg(not(unix))]
    {
        Ok(String::from_utf8(bytes)
            .map_err(|_| bad("non-Unicode context path"))?
            .into())
    }
}

fn read_pointer(path: &Path) -> io::Result<PathBuf> {
    stored_path(fs::read(path)?)
}

struct Context {
    _lock: fs::File,
    k: Kernel,
    claims: Vec<String>,
    inputs: Vec<PathBuf>,
    audit: String,
    claim_lock: Option<PathBuf>,
    adapter_inputs: String,
}

impl Context {
    fn load(out: &Path, id: &str, source_hash: &str) -> io::Result<Self> {
        let lock = fs::File::open(out.join("gate.lock"))?;
        lock.lock_shared()?;
        let root = fs::canonicalize(out.join("proof"))?;
        let marker = fs::read(out.join(MARKER))?;
        let mut fields = marker.split(|&b| b == 0);
        let header = std::str::from_utf8(fields.next().unwrap_or_default())
            .map_err(|_| bad("invalid source context"))?;
        let mut lines = header.lines();
        if lines.next() != Some("isorust-context-3")
            || lines.next() != Some(id)
            || lines.next() != Some(source_hash)
            || sha256(&fs::read(root.join("input.rs"))?) != source_hash
        {
            return Err(bad("source snapshot changed"));
        }
        let mut k = Kernel::new(root)?;
        if lines.next() != Some(&tool_id(&k)) {
            return Err(bad("prepared toolchain changed"));
        }
        let adapter_inputs = lines
            .next()
            .ok_or_else(|| bad("incomplete context"))?
            .to_owned();
        for row in lines {
            let mut cols = row.split('\t');
            let (Some(name), Some(key), Some(identity), None) =
                (cols.next(), cols.next(), cols.next(), cols.next())
            else {
                return Err(bad("invalid module in source context"));
            };
            if !name
                .split('.')
                .all(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'))
                || !cache::matches(&k.root.join(name.replace('.', "/")), key)
                || claim_lock::Inputs::checked_object(&k, name)? != identity
            {
                return Err(bad(format!("prepared object changed: {name}")));
            }
            k.keys.insert(name.into(), key.into());
        }
        if !k.keys.contains_key("Seal") {
            return Err(bad("missing prepared source seal"));
        }
        let mut next = || {
            fields
                .next()
                .ok_or_else(|| bad("incomplete registration in source context"))
        };
        let claims = std::str::from_utf8(next()?)
            .map_err(|_| bad("invalid registered names"))?
            .lines()
            .map(str::to_owned)
            .collect();
        let audit =
            String::from_utf8(next()?.to_vec()).map_err(|_| bad("invalid registered audit"))?;
        let raw = next()?;
        let claim_lock = if raw.is_empty() {
            None
        } else {
            Some(stored_path(raw.to_vec())?)
        };
        Ok(Self {
            _lock: lock,
            k,
            claims,
            audit,
            claim_lock,
            adapter_inputs,
            inputs: fields
                .map(|p| stored_path(p.to_vec()))
                .collect::<io::Result<_>>()?,
        })
    }

    fn find(source: &Path, location: &Path) -> io::Result<Self> {
        let id = source_id(source)?;
        let source_hash = sha256(&fs::read(source)?);
        let direct = if location.is_file() {
            Some(read_pointer(location)?)
        } else if location.join("gate.lock").is_file() {
            Some(location.to_owned())
        } else {
            None
        };
        if let Some(out) = direct {
            return Self::load(&out, &id, &source_hash).map_err(|e| bad(format!("{e}; {REFRESH}")));
        }
        let dir = location.join("isorust").join(&id);
        let mut valid = Vec::new();
        let mut reason = String::new();
        if dir.is_dir() {
            for entry in fs::read_dir(dir)? {
                let pointer = entry?.path();
                if pointer.extension().is_none_or(|e| e != "path") {
                    continue;
                }
                match read_pointer(&pointer).and_then(|out| Self::load(&out, &id, &source_hash)) {
                    Ok(context) => valid.push((pointer, context)),
                    Err(e) => reason = format!(" ({e})"),
                }
            }
        }
        match valid.len() {
            1 => Ok(valid.pop().unwrap().1),
            0 => Err(bad(format!(
                "no current source context in {}{reason}; {REFRESH}",
                location.display()
            ))),
            _ => Err(bad(format!(
                "multiple Cargo variants; choose a context file:\n{}",
                valid
                    .iter()
                    .map(|(p, _)| p.display().to_string())
                    .collect::<Vec<_>>()
                    .join("\n")
            ))),
        }
    }
}

struct Work(PathBuf);
impl Work {
    fn create(out: &Path) -> io::Result<Self> {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        loop {
            let path = out.join(format!(
                ".proof-edit-{}-{}",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(e),
            }
        }
    }
}
impl Drop for Work {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Print the import path for the prepared Rust source, e.g. for a Lean language server.
pub fn proof_path(source: &Path, location: &Path) -> io::Result<PathBuf> {
    Ok(Context::find(source, location)?.k.root)
}

/// Elaborate the current contract in the prepared module context and audit its registered claims.
pub fn proof_check(source: &Path, contract: &Path, location: &Path) -> io::Result<String> {
    let context = Context::find(source, location)?;
    for input in &context.inputs {
        fs::read(input).map_err(|e| {
            bad(format!(
                "cannot read declared contract input {}: {e}",
                input.display()
            ))
        })?;
    }
    let k = &context.k;
    let work = Work::create(k.root.parent().unwrap())?;
    let paths = context
        .inputs
        .iter()
        .map(PathBuf::as_path)
        .collect::<Vec<_>>();
    let contract_inputs = Contract {
        path: contract,
        claims: &[],
        inputs: &paths,
    };
    let inputs = claim_lock::Inputs::read(k, &contract_inputs, &[])?;
    if !context.adapter_inputs.is_empty() && inputs.edit_input_key() != context.adapter_inputs {
        return Err(bad(format!("registered module inputs changed; {REFRESH}")));
    }
    inputs.stage_edit(k, &work.0)?;
    fs::copy(k.root.join("input.rs"), work.0.join("input.rs"))?;
    let staged = work.0.join("DomainContract.lean");
    fs::copy(contract, &staged)?;
    let generated = k.root.join("DomainContract.lean");
    let setup = work.0.join("setup.json");
    fs::write(&setup, br#"{"name":"DomainContract","isModule":false,"importArts":{},"dynlibs":[],"plugins":[],"options":{}}"#)?;
    let mut cmd = k.cmd(&k.lean);
    cmd.env("LEAN_PATH", &work.0);
    cmd.args(["--error=hasSorry", "--stdin", "--setup"])
        .arg(setup);
    if !context.claims.is_empty() {
        cmd.arg("-o").arg(work.0.join("DomainContract.olean"));
    }
    cmd.arg(&generated)
        .stdin(Stdio::from(fs::File::open(&staged)?));
    let output = command(&mut cmd).map_err(|e| {
        bad(diagnostics::contract_locations(
            &e.to_string(),
            &generated,
            contract,
        ))
    })?;
    verify_log(&output)?;
    let mut log = diagnostics::contract_locations(&output, &generated, contract);
    if !context.claims.is_empty() {
        let seal = work.0.join("DomainSeal.lean");
        fs::write(&seal, &context.audit)?;
        let audit = command(
            k.cmd(&k.lean)
                .current_dir(&work.0)
                .env("LEAN_PATH", &work.0)
                .arg("-o")
                .arg(work.0.join("DomainSeal.olean"))
                .arg(seal),
        )
        .map_err(|e| diagnostics::registered_claims(e, contract))?;
        verify_log(&audit)?;
        if let Some(lock) = &context.claim_lock {
            // Both domain objects in this search path were elaborated by this edit.
            let hash = sha256(&fs::read(work.0.join("input.rs"))?);
            inputs
                .compare_edit(k, &work.0, &context.claims, &hash, lock)
                .map_err(|e| diagnostics::registered_claims(e, contract))?;
            log.push_str(&format!("Claim lock matched {}.\n", lock.display()));
        }
        log.push_str(&audit);
    }
    log.push_str(&format!(
        "Contract elaborated; {} registered claims checked.\n",
        context.claims.len()
    ));
    Ok(log)
}
