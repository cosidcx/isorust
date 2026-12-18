fn main() {
    isorust_build::cargo_contract(
        "src/kernel.rs",
        "Wire.lean",
        &[
            "Wire.source_parse",
            "Wire.source_serialize",
            "Wire.source_serialize_into",
            "Wire.write_invalid",
            "Wire.write_valid",
            "Wire.written_prefix",
            "Wire.write_length",
            "Wire.roundtrip",
            "Wire.sound",
            "Wire.malformed",
        ],
    )
    .expect("frame codec contract");
}
