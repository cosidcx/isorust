mod plain {
    ::iso_primitives::checked_module!(pub(crate) mod kernel);
}

mod caller {
    mod palette {
        pub const ACCENT: u8 = 7;
    }
    use palette::ACCENT as HIGHLIGHT;
    pub const MARK: u8 = 7;

    // A caller's textual macro is visible to child modules, too.
    macro_rules! include {
        () => {
            HIGHLIGHT
        };
    }
    pub const ACCENT: u8 = include!();

    ::iso_primitives::checked_module!(pub(crate) mod kernel);
}

fn main() {
    assert_eq!(caller::ACCENT, 7);
    assert_eq!((caller::MARK, caller::kernel::MARK), (7, b'!'));
    for x in u8::MIN..=u8::MAX {
        for enabled in [false, true] {
            let width = if enabled && x == b'!' { 513 } else { 0 };
            assert_eq!(caller::kernel::marked_width(x, enabled), width);
            assert_eq!(plain::kernel::marked_width(x, enabled), width);
        }
        for colour in [plain::kernel::swatch(x), caller::kernel::swatch(x)] {
            assert_eq!(colour, 1, "swatch({x})");
        }
        for next in [plain::kernel::increment(x), caller::kernel::increment(x)] {
            assert_eq!(next, x.wrapping_add(1), "increment({x})");
        }
    }
    println!("both caller scopes match the palette contract for all 256 inputs");
}
