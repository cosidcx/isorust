use std::{env, fs, path::PathBuf};
fn main() {
    println!("cargo:rerun-if-changed=implementation.rs");
    println!("cargo:rerun-if-changed=audited.sha256");
    let input = fs::read("implementation.rs").expect("read primitive source");
    let expected = include_str!("audited.sha256").trim();
    assert_eq!(
        isorust_fingerprint::sha256(&input),
        expected,
        "runtime primitive differs from the audited source"
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    fs::write(out.join("audited.tmp"), input).unwrap();
    fs::rename(out.join("audited.tmp"), out.join("audited.rs")).unwrap();
}
