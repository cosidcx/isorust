//! Compatibility spellings for the mandatory native gate.
use crate::{cargo_registered, Contract, Registration};
use std::{io, path::Path};

impl Registration<'_> {
    pub fn with_rustc_preflight(self) -> Self {
        self
    }
}

pub fn cargo_with_preflight(source: &Path, contract: Option<&Contract<'_>>) -> io::Result<()> {
    let r = Registration {
        contract,
        ..Registration::default()
    }
    .with_rustc_preflight();
    cargo_registered(source, &r)
}

pub fn cargo_contract_preflight(
    source: impl AsRef<Path>,
    path: impl AsRef<Path>,
    claims: &[&str],
) -> io::Result<()> {
    cargo_with_preflight(
        source.as_ref(),
        Some(&Contract {
            path: path.as_ref(),
            claims,
            inputs: &[],
        }),
    )
}
