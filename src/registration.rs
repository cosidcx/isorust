//! A single Cargo registration for a source snapshot and all its reviewed obligations.
use super::{bad, changed, claim_lock, Contract, Kernel};
use std::{collections::BTreeSet, env, io, path::Path};

pub mod evidence;
pub mod preflight;

/// Additional check after the mandatory native gate, called under the gate lock with the original path, the captured snapshot, and OUT_DIR.
pub type Preflight = fn(&Path, &Path, &Path) -> io::Result<()>;

/// A trusted adapter can supply modules needed before the downstream contract is elaborated.
pub struct ProofModule {
    pub name: String,
    pub source: String,
}

/// Generate and audit `theorem name : predicate arguments... := proof` in DomainSeal.
/// All the fields name declarations. A complex argument can be defined in a proof module.
pub struct Obligation {
    pub name: String,
    pub predicate: String,
    pub arguments: Vec<String>,
    pub proof: String,
}

#[derive(Default)]
pub struct Registration<'a> {
    pub contract: Option<&'a Contract<'a>>,
    pub claim_lock: Option<&'a Path>,
    pub preflight: Option<Preflight>,
    pub modules: Vec<ProofModule>,
    pub obligations: Vec<Obligation>,
}

impl<'a> Registration<'a> {
    pub fn new(contract: &'a Contract<'a>) -> Self {
        Self {
            contract: Some(contract),
            ..Self::default()
        }
    }

    pub fn with_lock(mut self, path: &'a Path) -> Self {
        self.claim_lock = Some(path);
        self
    }

    pub fn with_preflight(mut self, check: Preflight) -> Self {
        self.preflight = Some(check);
        self
    }

    /// Collect both handwritten and generated theorem names for the same audit and lock.
    pub(super) fn claims(&self) -> io::Result<Vec<&str>> {
        let Some(contract) = self.contract else {
            if self.claim_lock.is_some() || !self.obligations.is_empty() || !self.modules.is_empty()
            {
                return Err(bad(
                    "a claim lock or proof obligations require a domain contract",
                ));
            }
            return Ok(Vec::new());
        };
        let mut names = contract.claims.to_vec();
        names.extend(self.obligations.iter().map(|o| o.name.as_str()));
        if names.is_empty() {
            return Err(bad(
                "at least one named domain claim or obligation is required",
            ));
        }
        for n in &names {
            qualified(n)?;
        }
        Ok(names)
    }

    /// Dependencies apply even to handwritten multiline imports and reads during elaboration.
    pub(super) fn prepare(
        &self,
        k: &mut Kernel,
        inputs: &claim_lock::Inputs,
        snapshot: &str,
    ) -> io::Result<String> {
        let mut names = BTreeSet::new();
        let mut keys = Vec::new();
        let syslib = k
            .lean
            .parent()
            .and_then(Path::parent)
            .ok_or_else(|| bad("missing Lean sysroot"))?
            .join("lib/lean");
        for m in &self.modules {
            qualified(&m.name)?;
            let stem = m.name.replace('.', "/");
            if k.keys.contains_key(&m.name)
                || !names.insert(&m.name)
                || syslib.join(&stem).with_extension("olean").is_file()
                || matches!(
                    m.name.as_str(),
                    "Seal"
                        | "DomainSeal"
                        | "DomainContract"
                        | "ReplaySelected"
                        | "Driver"
                        | "ClaimReview"
                        | "IsoRust.ClaimManifest"
                )
            {
                return Err(bad(format!(
                    "reserved or duplicate registered module {}",
                    m.name
                )));
            }
            let file = k.root.join(stem).with_extension("lean");
            changed(&file, m.source.as_bytes())?;
            k.unit(
                &m.name,
                inputs.prepared_key(k, snapshot, &keys).as_bytes(),
                true,
            )?;
            keys.push(claim_lock::Inputs::checked_object(k, &m.name)?);
        }
        Ok(inputs.prepared_key(k, snapshot, &keys))
    }

    pub(super) fn seal(&self, names: &[&str]) -> io::Result<String> {
        let mut text =
            String::from("import DomainContract\nimport Seal\nimport IsoRust.PublicAPI\n");
        for m in &self.modules {
            text.push_str(&format!("import {}\n", qualified(&m.name)?));
        }
        for o in &self.obligations {
            let proof = qualified(&o.proof)?;
            let mut ty = format!("_root_.{}", qualified(&o.predicate)?);
            for a in &o.arguments {
                ty.push_str(&format!(" _root_.{}", qualified(a)?));
            }
            text.push_str(&format!(
                "check_iso_claim {proof}\ntheorem {} : {ty} := _root_.{proof}\n",
                qualified(&o.name)?
            ));
        }
        for n in names {
            let name = qualified(n)?;
            text.push_str(&format!("check_iso_claim {name}\n#print axioms {name}\n"));
        }
        Ok(text)
    }
}

fn qualified(name: &str) -> io::Result<String> {
    let mut segments = Vec::new();
    for s in name.split('.') {
        if s == "_"
            || !s
                .as_bytes()
                .first()
                .is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_')
            || !s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            return Err(bad(format!("invalid qualified Lean name {name:?}")));
        }
        segments.push(format!("«{s}»"));
    }
    Ok(segments.join("."))
}

pub fn cargo_registered(
    source: impl AsRef<Path>,
    registration: &Registration<'_>,
) -> io::Result<()> {
    let source = source.as_ref();
    println!("cargo:rerun-if-changed={}", source.display());
    println!("cargo:rerun-if-env-changed=ISORUST_LEAN");
    println!("cargo:rerun-if-env-changed=ISORUST_CACHE_DIR");
    if let Some(c) = registration.contract {
        println!("cargo:rerun-if-changed={}", c.path.display());
        for p in c.inputs {
            println!("cargo:rerun-if-changed={}", p.display());
        }
    }
    claim_lock::track(registration.contract, registration.claim_lock);
    println!("cargo:rerun-if-env-changed=XDG_CACHE_HOME");
    let out = env::var_os("OUT_DIR").ok_or_else(|| bad("Cargo OUT_DIR required"))?;
    let r = super::check_registered(source, None, Path::new(&out), registration, true)?;
    println!(
        "cargo:warning=IsoRust {}: {} checked, {} reused",
        &r.source_hash[..12],
        r.checked.len(),
        r.reused.len()
    );
    Ok(())
}

pub fn cargo_gate(source: impl AsRef<Path>) -> io::Result<()> {
    cargo_registered(source, &Registration::default())
}

pub fn cargo_contract(
    source: impl AsRef<Path>,
    path: impl AsRef<Path>,
    claims: &[&str],
) -> io::Result<()> {
    cargo_with(
        source.as_ref(),
        Some(&Contract {
            path: path.as_ref(),
            claims,
            inputs: &[],
        }),
    )
}

pub fn cargo_with(source: &Path, contract: Option<&Contract<'_>>) -> io::Result<()> {
    cargo_registered(
        source,
        &Registration {
            contract,
            ..Registration::default()
        },
    )
}

pub fn cargo_contract_locked(
    source: impl AsRef<Path>,
    path: impl AsRef<Path>,
    claims: &[&str],
    lock: impl AsRef<Path>,
) -> io::Result<()> {
    cargo_with_locked(
        source.as_ref(),
        &Contract {
            path: path.as_ref(),
            claims,
            inputs: &[],
        },
        lock,
    )
}

pub fn cargo_with_locked(
    source: &Path,
    contract: &Contract<'_>,
    lock: impl AsRef<Path>,
) -> io::Result<()> {
    cargo_registered(
        source,
        &Registration::new(contract).with_lock(lock.as_ref()),
    )
}
