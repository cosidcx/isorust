#![forbid(unsafe_code)]
include!(concat!(env!("OUT_DIR"), "/audited.rs"));

/// Declare a module containing the exact Rust snapshot published by the
/// calling package's IsoRust build script. Its types cannot acquire a custom destructor.
#[macro_export]
macro_rules! checked_module {
    ($vis:vis mod $name:ident) => {
        $vis mod $name {
            ::core::include!(::core::concat!(::core::env!("OUT_DIR"), "/checked.rs"));
            const _: () = {
                // Check explicit Drop in the final crate. Owned fields may still have drop glue.
                #[allow(dead_code)]
                trait IsoRustKernelTypeWithoutDrop {}
                #[allow(drop_bounds)]
                impl<T: ::core::ops::Drop> IsoRustKernelTypeWithoutDrop for T {}
                let expected: &[::core::primitive::u8] =
                    ::core::include!(::core::concat!(::core::env!("OUT_DIR"), "/checked-types.rs"));
                let compiled =
                    ::core::include_bytes!(::core::concat!(::core::env!("OUT_DIR"), "/checked.rs"));
                ::core::assert!(compiled.len() == expected.len(), "IsoRust snapshot mismatch");
                let mut i = 0;
                while i < expected.len() {
                    ::core::assert!(compiled[i] == expected[i], "IsoRust snapshot mismatch");
                    i += 1;
                }
            };
        }
    };
}
