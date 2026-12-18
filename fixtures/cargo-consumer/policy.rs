pub const MARK: u8 = b'!';
const WIDTH: u16 = 513;
const ACTIVE: bool = true;

pub fn marked_width(x: u8, enabled: bool) -> u16 {
    match enabled {
        ACTIVE => match x {
            MARK => WIDTH,
            _ => 0u16,
        },
        false => 0u16,
    }
}

pub fn swatch(x: u8) -> u8 {
    match x {
        HIGHLIGHT => 1u8,
        _ => 2u8,
    }
}

pub fn increment(x: u8) -> u8 {
    ::iso_primitives::wrapping_add8(x, 1u8)
}
