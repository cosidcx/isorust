use isorust_frame::{parse, serialize, serialize_into, Kind, WriteStatus};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    hint::black_box,
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};
struct Counting;
static EVENTS: AtomicUsize = AtomicUsize::new(0);
#[global_allocator]
static A: Counting = Counting;
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        EVENTS.fetch_add(1, Relaxed);
        unsafe { System.alloc(l) }
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        EVENTS.fetch_add(1, Relaxed);
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        EVENTS.fetch_add(1, Relaxed);
        unsafe { System.realloc(p, l, n) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
}
fn main() {
    let before = EVENTS.load(Relaxed);
    let mut wires = 0;
    let mut invalid = 0;
    for n in 0..=255 {
        let mut payload = [0u8; 256];
        for (i, b) in payload[..n].iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(13).wrapping_add(n as u8);
        }
        for kind in [Kind::Data, Kind::Ack] {
            let (header, borrowed) = serialize(kind, black_box(&payload[..n])).unwrap();
            assert_eq!(borrowed.as_ptr(), payload.as_ptr());
            let mut wire = [0xa5u8; 260];
            assert_eq!(
                serialize_into(&mut wire[..3 + n], kind, borrowed),
                WriteStatus::TooSmall {
                    required: (4 + n) as u128
                }
            );
            assert_eq!(wire, [0xa5; 260]);
            assert_eq!(
                serialize_into(black_box(&mut wire), kind, black_box(borrowed)),
                WriteStatus::Written(4 + n)
            );
            assert_eq!(&wire[..4], &header);
            assert_eq!(&wire[4..4 + n], borrowed);
            assert!(wire[4 + n..].iter().all(|&b| b == 0xa5));
            let (got, body) = parse(black_box(&wire[..4 + n])).unwrap();
            assert!(matches!(
                (kind, got),
                (Kind::Data, Kind::Data) | (Kind::Ack, Kind::Ack)
            ));
            assert_eq!(body, &payload[..n]);
            assert_eq!(body.as_ptr(), wire[4..].as_ptr());
            let (new_header, same) = serialize(got, body).unwrap();
            assert_eq!(new_header, header);
            assert_eq!(same, body);
            wires += 1;
            for i in [0, 1, 2, 3] {
                let mut corrupt = wire;
                corrupt[i] ^= 0x80;
                assert!(parse(&corrupt[..4 + n]).is_none());
                invalid += 1;
            }
            assert!(parse(&wire[..3 + n]).is_none());
            invalid += 1;
            assert!(parse(&wire[..5 + n]).is_none());
            invalid += 1;
        }
        if n == 255 {
            assert!(serialize(Kind::Data, &payload).is_none());
            assert_eq!(
                serialize_into(&mut [], Kind::Data, &payload),
                WriteStatus::Invalid
            );
        }
    }
    for n in 0..4 {
        assert!(parse(&[0; 4][..n]).is_none());
        invalid += 1;
    }
    let events = EVENTS.load(Relaxed) - before;
    assert_eq!(events, 0);
    println!("{wires} round trips, {invalid} malformed cases, borrowed pointer identity, {events} allocations");
}
