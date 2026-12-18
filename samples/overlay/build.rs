fn main() {
    isorust_build::cargo_contract(
        "src/kernel.rs",
        "Safety.lean",
        &["Overlay.source_safe", "Overlay.order_matters"],
    )
    .expect("ordered mount contract");
}
