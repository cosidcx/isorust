use isorust_frame::{serialize_into, Kind, WriteStatus};

const PAYLOAD: [u8; 3] = [0xfe, 3, 4];
const WIRE: [u8; 7] = [b'I', 2, 3, 5, 0xfe, 3, 4];
const FILL: u8 = 0xa5;

#[test]
fn empty_destination_reports_the_whole_size() {
    assert_eq!(
        serialize_into(&mut [], Kind::Ack, &PAYLOAD),
        WriteStatus::TooSmall { required: 7 }
    );
}

#[test]
fn exact_fit_writes_the_whole_frame() {
    let mut out = [FILL; WIRE.len()];
    assert_eq!(
        serialize_into(&mut out, Kind::Ack, &PAYLOAD),
        WriteStatus::Written(WIRE.len())
    );
    assert_eq!(out, WIRE);
}

#[test]
fn one_byte_short_preserves_every_byte() {
    let mut out = [FILL; WIRE.len() - 1];
    assert_eq!(
        serialize_into(&mut out, Kind::Ack, &PAYLOAD),
        WriteStatus::TooSmall { required: 7 }
    );
    assert_eq!(out, [FILL; WIRE.len() - 1]);
}

#[test]
fn writes_only_the_frame_prefix_of_the_borrowed_slice() {
    let mut backing = [FILL; 12];
    let WriteStatus::Written(n) = serialize_into(&mut backing[1..10], Kind::Ack, &PAYLOAD) else {
        panic!("valid frame should fit");
    };
    assert_eq!(&backing[1..][..n], &WIRE);
    assert_eq!(backing[0], FILL);
    assert_eq!(&backing[1 + n..], &[FILL; 4]);
}

#[test]
fn invalid_payload_takes_precedence_over_capacity() {
    let mut out = [FILL; 260];
    for capacity in [0, 260] {
        assert_eq!(
            serialize_into(&mut out[..capacity], Kind::Data, &[0; 256]),
            WriteStatus::Invalid
        );
        assert_eq!(out, [FILL; 260]);
    }
}
