#[derive(Clone, Copy)]
pub enum Color {
    Default,
    Idx(u8),
    Rgb(u8, u8, u8),
}

#[derive(Clone, Copy)]
pub enum PenColor {
    Default,
    Palette { index: u8 },
    Rgb { r: u8, g: u8, b: u8 },
}

pub fn capture_color(color: Color) -> PenColor {
    match color {
        Color::Default => PenColor::Default,
        Color::Idx(index) => PenColor::Palette { index },
        Color::Rgb(r, g, b) => PenColor::Rgb { r, g, b },
    }
}

pub fn rgb_channels(pen: Option<PenColor>) -> Option<[u8; 3]> {
    match pen {
        Option::Some(PenColor::Rgb { b, r, g }) => Option::Some([r, g, b]),
        Option::Some(PenColor::Palette { index: _ }) => Option::None,
        Option::Some(PenColor::Default) => Option::None,
        Option::None => Option::None,
    }
}

pub fn captured_rgb(color: Color) -> Option<[u8; 3]> {
    rgb_channels(Option::Some(capture_color(color)))
}
