use iso_primitives::bounded_loop;
use std::cell::Cell;

#[test]
fn calls_match_the_entry_limit_or_first_exit() {
    for (limit, stop_at, expected_calls, expected) in [
        (0, 1, 0, Ok(0)),
        (3, 4, 3, Ok(3)),
        (8, 2, 2, Err(2)),
        (3, 3, 3, Err(3)),
        (u16::MAX, u32::MAX, u16::MAX.into(), Ok(u16::MAX)),
    ] {
        let calls = Cell::new(0u32);
        let result = bounded_loop(limit, 0u16, |state| {
            let n = calls.get() + 1;
            calls.set(n);
            if n == stop_at {
                Err(n)
            } else {
                Ok(state + 1)
            }
        });
        assert_eq!((calls.get(), result), (expected_calls, expected));
    }
}
