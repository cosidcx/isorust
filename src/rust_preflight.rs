//! Typecheck the frozen kernel in an independently compiled Rust 2021 item scope.
use super::{bad, changed, command, sha256};
use std::{env, ffi::OsString, fs, io, path::Path, process::Command};

const PRIMITIVES: &[u8] = include_bytes!("../primitives/implementation.rs");
const AUDIT: &str = include_str!("../primitives/audited.sha256");

pub(super) fn check(source: &Path, snapshot: &Path, out: &Path) -> io::Result<()> {
    if sha256(PRIMITIVES) != AUDIT.trim() {
        return Err(bad(
            "rustc preflight: primitive source differs from its audit",
        ));
    }
    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let target = match env::var_os("TARGET") {
        Some(t) => t,
        None => command(Command::new(&rustc).arg("-vV"))?
            .lines()
            .find_map(|l| l.strip_prefix("host: "))
            .ok_or_else(|| bad("rustc did not report its host target"))?
            .into(),
    };
    let flags = env::var("CARGO_ENCODED_RUSTFLAGS").unwrap_or_default();
    let compiler = || {
        let mut cmd = if let Some(wrapper) = env::var_os("RUSTC_WRAPPER").filter(|p| !p.is_empty())
        {
            let mut cmd = Command::new(wrapper);
            cmd.arg(&rustc);
            cmd
        } else {
            Command::new(&rustc)
        };
        cmd.args([
            "--crate-type=lib",
            "--edition=2021",
            "--emit=metadata",
            "--target",
        ])
        .arg(&target)
        .args(flags.split('\x1f').filter(|arg| !arg.is_empty()));
        cmd
    };
    let dir = out.join("rust-preflight");
    fs::create_dir_all(&dir)?;
    let primitives = dir.join("audited.rs");
    let metadata = dir.join("libiso_primitives.rmeta");
    changed(&primitives, PRIMITIVES)?;
    command(
        compiler()
            .args(["--crate-name", "iso_primitives"])
            .arg(&primitives)
            .arg("-o")
            .arg(&metadata),
    )
    .map_err(|e| {
        bad(format!(
            "rustc preflight (audited primitives for {}):\n{e}",
            target.to_string_lossy()
        ))
    })?;

    let wrapper = dir.join("kernel.rs");
    changed(
        &wrapper,
        b"pub mod kernel { ::core::include!(::core::env!(\"ISORUST_PREFLIGHT_INPUT\")); }\n",
    )?;
    let mut dependency = OsString::from("iso_primitives=");
    dependency.push(metadata);
    let mut remap = snapshot.as_os_str().to_owned();
    remap.push("=");
    remap.push(std::path::absolute(source)?);
    command(
        compiler()
            .arg("--extern")
            .arg(dependency)
            .arg("--remap-path-prefix")
            .arg(remap)
            .env("ISORUST_PREFLIGHT_INPUT", snapshot)
            .arg(wrapper)
            .arg("-o")
            .arg(dir.join("kernel.rmeta")),
    )
    .map_err(|e| bad(format!("rustc preflight (independent kernel scope):\n{e}")))?;
    Ok(())
}
