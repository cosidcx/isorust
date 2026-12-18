//! Build-time source/certificate gate for IsoRust. No runtime or solver dependency.
#![forbid(unsafe_code)]

mod claim_lock;
pub use registration::evidence::{cargo_evidence, EvidenceDecision};
pub use registration::preflight::{cargo_contract_preflight, cargo_with_preflight};
mod registration;
pub use registration::{
    cargo_contract, cargo_contract_locked, cargo_gate, cargo_registered, cargo_with,
    cargo_with_locked, Obligation, Preflight, ProofModule, Registration,
};
mod cache;
mod diagnostics;
mod proof_context;
mod rust_preflight;
use diagnostics::bad;
pub use proof_context::{proof_check, proof_path};

use isorust_fingerprint::sha256;
use std::{
    collections::BTreeMap,
    env, fs, io,
    path::{Path, PathBuf},
    process::Command,
};

const LIB: &[(&str, &str)] = &[
    ("IsoRust.Core", include_str!("../lean/IsoRust/Core.lean")),
    (
        "IsoRust.PrimitiveLaws",
        include_str!("../lean/IsoRust/PrimitiveLaws.lean"),
    ),
    (
        "IsoRust.Syntax",
        include_str!("../lean/IsoRust/Syntax.lean"),
    ),
    (
        "IsoRust.LexLaws",
        include_str!("../lean/IsoRust/LexLaws.lean"),
    ),
    (
        "IsoRust.Schema",
        include_str!("../lean/IsoRust/Schema.lean"),
    ),
    ("IsoRust.Ops", include_str!("../lean/IsoRust/Ops.lean")),
    (
        "IsoRust.Coverage",
        include_str!("../lean/IsoRust/Coverage.lean"),
    ),
    (
        "IsoRust.Compiler",
        include_str!("../lean/IsoRust/Compiler.lean"),
    ),
    (
        "IsoRust.Framing",
        include_str!("../lean/IsoRust/Framing.lean"),
    ),
    (
        "IsoRust.Certificate",
        include_str!("../lean/IsoRust/Certificate.lean"),
    ),
    (
        "IsoRust.PublicAPI",
        include_str!("../lean/IsoRust/PublicAPI.lean"),
    ),
    ("IsoRust.Emit", include_str!("../lean/IsoRust/Emit.lean")),
    (
        "IsoRust.Packets",
        include_str!("../lean/IsoRust/Packets.lean"),
    ),
    ("IsoRust.Bytes", include_str!("../lean/IsoRust/Bytes.lean")),
];
const DRIVER: &str = include_str!("../lean/Driver.lean");
fn changed(p: &Path, b: &[u8]) -> io::Result<()> {
    if fs::read(p).is_ok_and(|old| old == b) {
        return Ok(());
    }
    if let Some(parent) = p.parent() {
        fs::create_dir_all(parent)?;
    }
    let temp = p.with_extension("writing");
    fs::write(&temp, b)?;
    fs::rename(temp, p)
}
fn command(cmd: &mut Command) -> io::Result<String> {
    let result = cmd.output()?;
    let output = format!(
        "{}{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    if !result.status.success() {
        return Err(bad(format!(
            "{} {}\n{}",
            cmd.get_program().to_string_lossy(),
            result.status,
            output
        )));
    }
    Ok(output)
}
fn verify_log(text: &str) -> io::Result<()> {
    if text.contains("sorryAx") || text.contains("uses 'sorry'") {
        return Err(bad("unchecked proof placeholder"));
    }
    for part in text.split("depends on axioms: [").skip(1) {
        let (names, _) = part
            .split_once(']')
            .ok_or_else(|| bad("unrecognized axiom report"))?;
        for n in names.split(',').map(str::trim) {
            if !matches!(n, "propext" | "Quot.sound" | "Classical.choice") {
                return Err(bad(format!("unexpected axiom: {n}")));
            }
        }
    }
    Ok(())
}

pub struct Check {
    pub checked: Vec<String>,
    pub reused: Vec<String>,
    pub source_hash: String,
}
struct Kernel {
    root: PathBuf,
    lean: PathBuf,
    library_cache: cache::LibraryCache,
    version: String,
    keys: BTreeMap<String, String>,
    edges: BTreeMap<String, Vec<String>>,
    checked: Vec<String>,
    reused: Vec<String>,
}
impl Kernel {
    fn cmd(&self, exe: &Path) -> Command {
        let mut cmd = Command::new(exe);
        cmd.current_dir(&self.root);
        for (k, _) in env::vars_os() {
            if k.to_string_lossy().starts_with("LEAN_") {
                cmd.env_remove(k);
            }
        }
        cmd.env("LEAN_PATH", &self.root)
            .env("LEAN_NUM_THREADS", "2");
        let mut paths = vec![self.lean.parent().unwrap().to_path_buf()];
        paths.extend(env::split_paths(&env::var_os("PATH").unwrap_or_default()));
        if let Ok(path) = env::join_paths(paths) {
            cmd.env("PATH", path);
        }
        cmd
    }
    fn new(root: PathBuf) -> io::Result<Self> {
        let (lean, mut version) = diagnostics::toolchain()?;
        version.push_str(&sha256(include_bytes!("lib.rs")));
        Ok(Self {
            root,
            library_cache: cache::LibraryCache::new(&lean)?,
            lean,
            version,
            keys: BTreeMap::new(),
            edges: BTreeMap::new(),
            checked: vec![],
            reused: vec![],
        })
    }
    fn unit(&mut self, name: &str, extra: &[u8], replay: bool) -> io::Result<()> {
        if !name
            .split('.')
            .all(|n| !n.is_empty() && n.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'))
        {
            return Err(bad("invalid module name"));
        }
        let stem = self.root.join(name.replace('.', "/"));
        let src = stem.with_extension("lean");
        let text = fs::read_to_string(&src)?;
        let mut input = vec![
            self.version.clone(),
            "isorust-cache-v1".into(),
            name.into(),
            sha256(text.as_bytes()),
            sha256(extra),
            replay.to_string(),
        ];
        let library = LIB.iter().any(|&(n, source)| n == name && source == text);
        if library {
            input.push(self.library_cache.identity.clone());
        }
        let mut imports = Vec::new();
        for line in text.lines() {
            let mut words = line.split("--").next().unwrap_or("").split_whitespace();
            let first = words
                .by_ref()
                .find(|w| !matches!(*w, "public" | "private" | "meta" | "all"));
            if first == Some("import") {
                for dep in words.filter(|w| *w != "all") {
                    if let Some(key) = self.keys.get(dep) {
                        imports.push(dep.to_owned());
                        input.push(format!("{dep} {key}"));
                    }
                }
            }
        }
        // Handwritten contracts can use comments, unusual import layout or local macros.
        // Every domain proof observes at most the certified source interface plus declared inputs.
        if name == "DomainContract" && !imports.iter().any(|dep| dep == "Seal") {
            let seal = self
                .keys
                .get("Seal")
                .ok_or_else(|| bad("missing source seal"))?;
            imports.push("Seal".into());
            input.push(format!("Seal {seal}"));
        }
        self.edges.insert(name.to_owned(), imports);
        let key = sha256(input.join("\n").as_bytes());
        let receipt = stem.with_extension("receipt");
        let artifact = stem.with_extension("olean");
        let mut shared = None;
        let local = cache::matches(&stem, &key);
        if library && !local {
            shared = self.library_cache.entry(&key);
        }
        let restored = match &shared {
            Some(entry) => entry.restore(&key, &stem)?,
            None => false,
        };
        if local || restored {
            self.reused.push(name.into());
            self.keys.insert(name.into(), key);
            return Ok(());
        }
        if receipt.exists() {
            fs::remove_file(&receipt)?;
        }
        if library {
            cache::clear(&stem)?;
        }
        let mut cmd = self.cmd(&self.lean);
        if name == "DomainContract" {
            cmd.arg("--error=hasSorry");
        }
        cmd.arg("-o").arg(&artifact).arg(&src);
        let output =
            command(&mut cmd).map_err(|e| bad(format!("certificate rejected [{name}]\n{e}")))?;
        verify_log(&output)?;
        if replay {
            // Same replayFromImports as the upstream leanchecker binary, on an exact module.
            // Its CLI searches the whole installed olean tree for every name prefix.
            let script = format!("import LeanChecker\n#eval do\n  Lean.initSearchPath (← Lean.findSysroot)\n  replayFromImports \"{name}\".toName\n");
            let runner = self.root.join("ReplaySelected.lean");
            changed(&runner, script.as_bytes())?;
            command(self.cmd(&self.lean).arg(&runner))
                .map_err(|e| bad(format!("kernel replay rejected [{name}]\n{e}")))?;
        }
        let objects = cache::Objects::read(&stem)?;
        let contents = objects.receipt(&key);
        changed(&receipt, contents.as_bytes())?;
        if let Some(entry) = shared {
            // A full/read-only/disappearing cache cannot invalidate the successful local check.
            let _ = entry.publish(&objects, &contents);
        }
        self.checked.push(name.into());
        self.keys.insert(name.into(), key);
        Ok(())
    }
}

/// Check a proposal against the literal source bytes. Different proposals never override the source anchor.
pub fn check(source: &Path, proposal: Option<&Path>, out: &Path) -> io::Result<Check> {
    check_with(source, proposal, out, None)
}

/// The domain supplies the propositions it wants to ship. Faithfulness is checked independently first.
pub struct Contract<'a> {
    pub path: &'a Path,
    pub claims: &'a [&'a str],
    pub inputs: &'a [&'a Path],
}

pub fn check_with(
    source: &Path,
    proposal: Option<&Path>,
    out: &Path,
    contract: Option<&Contract<'_>>,
) -> io::Result<Check> {
    check_registered(
        source,
        proposal,
        out,
        &Registration {
            contract,
            ..Registration::default()
        },
        false,
    )
}

fn check_registered(
    source: &Path,
    proposal: Option<&Path>,
    out: &Path,
    registration: &Registration<'_>,
    cargo: bool,
) -> io::Result<Check> {
    let source_id = proof_context::source_id(source)?;
    let names = registration.claims()?;
    let bytes = fs::read(source)?;
    let proposed = match proposal {
        None => bytes.clone(),
        Some(p) => fs::read(p)?,
    };
    fs::create_dir_all(out)?;
    let out = fs::canonicalize(out)?;
    let _lock = fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .write(true)
        .open(out.join("gate.lock"))?;
    _lock.lock()?;
    proof_context::invalidate(&out)?;
    let proof = out.join("proof");
    fs::create_dir_all(&proof)?;
    let snapshot = proof.join("input.rs");
    changed(&snapshot, &bytes)?;
    rust_preflight::check(source, &snapshot, &out)?;
    if let Some(preflight) = registration.preflight {
        preflight(source, &snapshot, &out)?;
        if fs::read(&snapshot)? != bytes {
            return Err(bad("preflight modified the captured source snapshot"));
        }
    }
    let mut k = Kernel::new(proof.clone())?;
    changed(&proof.join("proposal.rs"), &proposed)?;
    for &(n, s) in LIB {
        changed(
            &proof.join(n.replace('.', "/")).with_extension("lean"),
            s.as_bytes(),
        )?;
        k.unit(
            n,
            &[],
            n == "IsoRust.Certificate" || n == "IsoRust.LexLaws" || n == "IsoRust.PrimitiveLaws",
        )?;
    }
    changed(&proof.join("Driver.lean"), DRIVER.as_bytes())?;
    command(
        k.cmd(&k.lean)
            .arg("--run")
            .arg(proof.join("Driver.lean"))
            .arg(proof.join("input.rs"))
            .arg(proof.join("proposal.rs"))
            .arg(&proof),
    )?;
    let manifest = fs::read_to_string(proof.join("modules"))?;
    for n in manifest.lines() {
        k.unit(
            n,
            if n == "Tape" { &bytes } else { &[] },
            n.starts_with("Fn_") || n == "Anchor" || n == "Exports" || n == "LayoutCertificates",
        )?;
    }
    if !k.keys.contains_key("Anchor") || !k.keys.contains_key("Exports") {
        return Err(bad("no whole-file certificate"));
    }
    let seal = "import Exports\nimport IsoRust.Bytes\nimport IsoRust.PublicAPI\nopen IsoRust\nset_option maxRecDepth 100000\ntheorem originalTape : Tape.bytes = include_iso_bytes \"input.rs\" := rfl\ntheorem checkedSnapshot : Bound (include_iso_bytes \"input.rs\") Anchor.entries := Anchor.sealed\n#print axioms checkedSnapshot\ncheck_iso_exports \"input.rs\"\n";
    changed(&proof.join("Seal.lean"), seal.as_bytes())?;
    let types = fs::read_to_string(proof.join("native-types"))?;
    let seal_inputs = format!(
        "{}\n{}\n{}",
        sha256(&bytes),
        sha256(manifest.as_bytes()),
        sha256(types.as_bytes())
    );
    k.unit("Seal", seal_inputs.as_bytes(), true)?;
    let hash = sha256(&bytes);
    let checks = registration.seal(&names)?;
    let context = proof_context::Plan::new(&source_id, &hash, registration, &names, checks);
    if registration.contract.is_some() {
        claim_lock::prepare_inspector(&mut k)?;
    }
    if registration.modules.is_empty() {
        context.save(&out, &k, cargo, None)?;
    }
    if let Some(c) = registration.contract {
        let inputs = claim_lock::Inputs::read(&k, c, &registration.modules)?;
        let domain_key = registration.prepare(&mut k, &inputs, &hash)?;
        if !registration.modules.is_empty() {
            context.save(&out, &k, cargo, Some(inputs.edit_input_key()))?;
        }
        let domain = fs::read(c.path)?;
        let staged = proof.join("DomainContract.lean");
        changed(&staged, &domain)?;
        k.unit("DomainContract", domain_key.as_bytes(), true)
            .map_err(|e| {
                bad(diagnostics::contract_locations(
                    &e.to_string(),
                    &staged,
                    c.path,
                ))
            })?;
        changed(&proof.join("DomainSeal.lean"), context.audit.as_bytes())?;
        k.unit("DomainSeal", &bytes, true)
            .map_err(|e| diagnostics::registered_claims(e, c.path))?;
        inputs
            .review(&mut k, &names, &hash, registration.claim_lock, &out)
            .map_err(|e| diagnostics::registered_claims(e, c.path))?;
    }
    let mut report = String::from("module\tkey\taction\timports\n");
    for (name, key) in &k.keys {
        let action = if k.checked.contains(name) {
            "checked"
        } else {
            "reused"
        };
        report.push_str(&format!(
            "{name}\t{key}\t{action}\t{}\n",
            k.edges[name].join(",")
        ));
    }
    changed(&out.join("dependencies.tsv"), report.as_bytes())?;
    // Use the original program's checked shapes. A consumer compiling across a publication
    // boundary must reject mixed generations, including when the new program has fewer types.
    let mut native_types = String::from("{\n");
    for name in types.lines() {
        native_types.push_str(&format!(
            "    impl IsoRustKernelTypeWithoutDrop for self::{name} {{}}\n"
        ));
    }
    native_types.push_str("    b\"");
    native_types.extend(bytes.iter().flat_map(|b| b.escape_ascii()).map(char::from));
    native_types.push_str("\"\n}\n");
    changed(&out.join("checked-types.rs"), native_types.as_bytes())?;
    // Publish exactly the bytes read before checking, never bytes re-read from an editable path.
    changed(&out.join("checked.rs"), &bytes)?;
    Ok(Check {
        checked: k.checked,
        reused: k.reused,
        source_hash: sha256(&bytes),
    })
}
