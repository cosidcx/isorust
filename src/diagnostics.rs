use std::{
    env, fmt, io,
    path::{Path, PathBuf},
    process::Command,
};

// io::Error and Result::expect use the inner Debug formatter on the Cargo panic path.
struct Message(String);
impl fmt::Display for Message {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}
impl fmt::Debug for Message {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
impl std::error::Error for Message {}
pub(super) fn bad(message: impl Into<String>) -> io::Error {
    io::Error::other(Message(message.into()))
}

pub(super) fn toolchain() -> io::Result<(PathBuf, String)> {
    let requested = PathBuf::from(env::var_os("ISORUST_LEAN").unwrap_or_else(|| "lean".into()));
    let hint = |detail: String| {
        bad(format!("IsoRust requires official Lean 4.36.0 with leanchecker. {detail}\nSet ISORUST_LEAN to the absolute path of that installation's bin/lean, or add its bin directory to PATH."))
    };
    let prefix = super::command(Command::new(&requested).arg("--print-prefix")).map_err(|e| {
        hint(format!(
            "Could not query {} --print-prefix: {e}",
            requested.display()
        ))
    })?;
    let bin = Path::new(prefix.trim()).join("bin");
    let lean = bin.join("lean");
    let version = super::command(Command::new(&lean).arg("--version"))
        .map_err(|e| hint(format!("Could not query {} --version: {e}", lean.display())))?;
    if !version.starts_with("Lean (version 4.36.0,") {
        return Err(hint(format!(
            "{} reported {}",
            lean.display(),
            version.trim()
        )));
    }
    if !bin.join("leanchecker").is_file() {
        return Err(hint(format!(
            "Missing {}.",
            bin.join("leanchecker").display()
        )));
    }
    Ok((lean, version))
}

pub(super) fn contract_locations(text: &str, generated: &Path, original: &Path) -> String {
    let absolute = std::path::absolute(original).unwrap_or_else(|_| original.to_owned());
    let generated_path = generated.to_string_lossy();
    let generated_name = generated.file_name().unwrap().to_string_lossy();
    let mut result = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let suffix = line
            .strip_prefix(generated_path.as_ref())
            .or_else(|| line.strip_prefix(generated_name.as_ref()));
        let position = suffix.and_then(|s| s.strip_prefix(':')).and_then(|s| {
            let (row, rest) = s.split_once(':')?;
            let (col, _) = rest.split_once(':')?;
            Some((row.parse::<usize>().ok()?, col.parse::<usize>().ok()?))
        });
        if let (Some(suffix), Some(_)) = (suffix, position) {
            result.push_str(&absolute.to_string_lossy());
            result.push_str(suffix);
        } else {
            result.push_str(line);
        }
    }
    result
}

pub(super) fn registered_claims(error: io::Error, contract: &Path) -> io::Error {
    let path = std::path::absolute(contract).unwrap_or_else(|_| contract.to_owned());
    bad(format!("registered claims for {}\n{error}", path.display()))
}
