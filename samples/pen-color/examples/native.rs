use isorust_pen_color::{capture_color, captured_rgb, rgb_channels, Color, PenColor};
use std::hint::black_box;

fn main() {
    assert!(matches!(capture_color(Color::Default), PenColor::Default));
    assert_eq!(captured_rgb(Color::Default), None);
    assert_eq!(rgb_channels(None), None);
    for index in 0..=u8::MAX {
        assert!(matches!(
            capture_color(Color::Idx(index)),
            PenColor::Palette { index: got } if got == index
        ));
        assert_eq!(captured_rgb(Color::Idx(index)), None);
    }
    for r in 0..=u8::MAX {
        for g in 0..=u8::MAX {
            for b in 0..=u8::MAX {
                assert_eq!(
                    rgb_channels(black_box(Some(PenColor::Rgb { r, g, b }))),
                    Some([r, g, b])
                );
                let color = black_box(Color::Rgb(r, g, b));
                let PenColor::Rgb {
                    r: red,
                    g: green,
                    b: blue,
                } = capture_color(color)
                else {
                    panic!("RGB capture lost its tag");
                };
                assert_eq!([red, green, blue], [r, g, b]);
                assert_eq!(captured_rgb(color), Some([r, g, b]));
            }
        }
    }
    println!("default, 256 palette indices and 16777216 RGB capture/readback triples passed");
}
