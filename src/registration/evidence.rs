//! Register source-bound sufficient-evidence obligations in the common domain seal.
use super::qualified;
use crate::{cargo_registered, Contract, Obligation, ProofModule, Registration};
use std::{collections::BTreeSet, io, path::Path};

pub struct EvidenceDecision<'a> {
    pub function: &'a str,
    pub model: &'a str,
    pub proof: &'a str,
}

impl Registration<'_> {
    pub fn with_evidence(mut self, decisions: &[EvidenceDecision<'_>]) -> io::Result<Self> {
        if decisions.is_empty() {
            return Err(io::Error::other(
                "at least one evidence decision is required",
            ));
        }
        let mut calls =
            String::from("import Seal\nimport IsoRust.Evidence\nnamespace EvidenceCalls\n");
        let mut declared = BTreeSet::new();
        for (i, d) in decisions.iter().enumerate() {
            let name = qualified(d.function)?;
            if d.function.contains('.') {
                return Err(io::Error::other(
                    "expected an unqualified source function name",
                ));
            }
            if declared.insert(d.function) {
                calls.push_str(&format!(
                    "abbrev {name} := iso_source_decision \"input.rs\" \"{}\"\n",
                    d.function
                ));
            }
            self.obligations.push(Obligation {
                name: format!("IsoRustEvidenceSeal.decision{i}"),
                predicate: "IsoRust.Evidence.Sufficient".into(),
                arguments: vec![d.model.into(), format!("EvidenceCalls.{}", d.function)],
                proof: d.proof.into(),
            });
        }
        calls.push_str("end EvidenceCalls\n");
        self.modules.push(ProofModule {
            name: "IsoRust.Evidence".into(),
            source: include_str!("../../lean/IsoRust/Evidence.lean").into(),
        });
        self.modules.push(ProofModule {
            name: "EvidenceCalls".into(),
            source: calls,
        });
        Ok(self)
    }
}

pub fn cargo_evidence(
    source: impl AsRef<Path>,
    contract: &Contract<'_>,
    decisions: &[EvidenceDecision<'_>],
) -> io::Result<()> {
    cargo_registered(
        source,
        &Registration::new(contract).with_evidence(decisions)?,
    )
}
