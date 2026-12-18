fn main() {
    isorust_build::cargo_contract_locked(
        "policy.rs",
        "Palette.lean",
        &["Palette.colour", "Palette.next", "Palette.mark", "Palette.width"],
        "claims.lock",
    )
    .expect("palette contract");
}
