fn main() {
    isorust_build::cargo_contract(
        "src/kernel.rs",
        "Capture.lean",
        &[
            "Capture.default_color",
            "Capture.palette_index",
            "Capture.read_rgb",
            "Capture.palette_has_no_rgb",
            "Capture.capture_injective",
            "Capture.truecolor",
        ],
    )
    .expect("terminal color capture contract");
}
