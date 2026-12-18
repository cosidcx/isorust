fn main() {
    isorust_build::cargo_contract("src/kernel.rs", "Pcg.lean", &["Pcg.source_step"])
        .expect("PCG32 transition and output contract");
}
