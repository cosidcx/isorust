#[derive(Clone, Copy)]
pub enum Kind { Data, Ack }

fn tag(kind: Kind) -> u8 {
    match kind { Kind::Data => 1u8, Kind::Ack => 2u8 }
}

fn add_byte(sum: u8, octet: &u8) -> u8 {
    ::iso_primitives::wrapping_add8(sum, *octet)
}

pub fn checksum(payload: &[u8]) -> u8 {
    ::iso_primitives::fold_slice(payload, 0u8, add_byte)
}

pub fn serialize(kind: Kind, payload: &[u8]) -> Option<([u8; 4], &[u8])> {
    match ::iso_primitives::length8(payload) {
        Option::None => Option::None,
        Option::Some(n) => Option::Some(([b'I', tag(kind), n, checksum(payload)], payload)),
    }
}

pub fn serialize_into(out: &mut [u8], kind: Kind, payload: &[u8]) -> ::iso_primitives::WriteStatus {
    ::iso_primitives::write_segments(out, serialize(kind, payload))
}

fn check_payload(kind: Kind, len: u8, remaining: &[u8]) -> Option<(Kind, &[u8])> {
    match ::iso_primitives::split_first(remaining) {
        Option::None => Option::None,
        Option::Some((expected, body)) => match ::iso_primitives::length8(body) {
            Option::None => Option::None,
            Option::Some(actual) => if ::iso_primitives::eq8(actual, len) {
                if ::iso_primitives::eq8(checksum(body), expected) {
                    Option::Some((kind, body))
                } else { Option::None }
            } else { Option::None },
        },
    }
}

fn length_field(kind: Kind, tail: &[u8]) -> Option<(Kind, &[u8])> {
    match ::iso_primitives::split_first(tail) {
        Option::None => Option::None,
        Option::Some((size, rest)) => check_payload(kind, size, rest),
    }
}

fn kind_field(tail: &[u8]) -> Option<(Kind, &[u8])> {
    match ::iso_primitives::split_first(tail) {
        Option::Some((1u8, rest)) => length_field(Kind::Data, rest),
        Option::Some((2u8, rest)) => length_field(Kind::Ack, rest),
        _ => Option::None,
    }
}

pub fn parse(input: &[u8]) -> Option<(Kind, &[u8])> {
    match ::iso_primitives::split_first(input) {
        Option::Some((b'I', tail)) => kind_field(tail),
        _ => Option::None,
    }
}
