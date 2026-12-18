use iso_primitives::{bounded_view, checked_add8, split_first, try_fold_slice, wrapping_add8};
use std::cell::Cell;

#[test]
fn borrowed_ranges_retain_their_backing_and_offset() {
    let bytes: Vec<_> = (0..251).map(|i| i as u8).collect();
    for start in (0u16..=256).chain([u16::MAX]) {
        for len in [0, 1, 2, 17, 128, 249, 251, 252, u16::MAX] {
            let expected = bytes.get(start as usize..start as usize + len as usize);
            let actual = bounded_view(&bytes, start, len);
            assert_eq!(actual, expected);
            if let Some(actual) = actual {
                assert_eq!(actual.as_ptr(), bytes.as_ptr().wrapping_add(start as usize));
                if let Some((first, tail)) = split_first(actual) {
                    assert_eq!(first, bytes[start as usize]);
                    assert_eq!(tail.as_ptr(), actual.as_ptr().wrapping_add(1));
                }
            }
        }
    }
}

#[test]
fn short_circuit_stops_on_the_first_error() {
    let calls = Cell::new(0);
    let got = try_fold_slice(&[1u8, 2, 255, 0], 0u8, |s, b| {
        calls.set(calls.get() + 1);
        if *b == 255 { Err(*b) } else { Ok(wrapping_add8(s, *b)) }
    });
    assert_eq!(got, Err(255));
    assert_eq!(calls.get(), 3);
}

#[test]
fn every_byte_pair_has_the_specified_overflow_behavior() {
    for a in u8::MIN..=u8::MAX {
        for b in u8::MIN..=u8::MAX {
            let mathematical = u16::from(a) + u16::from(b);
            assert_eq!(u16::from(wrapping_add8(a,b)), mathematical % 256);
            assert_eq!(checked_add8(a,b), u8::try_from(mathematical).ok());
        }
    }
}
