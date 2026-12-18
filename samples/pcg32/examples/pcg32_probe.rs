use isorust_pcg32::{step, Pcg32};
use std::io::{self, BufRead};

// The ordinary Rust calculation from rand_pcg 0.10.2 (pcg64.rs).
fn reference(old: u64, increment: u64) -> (u64, u32) {
    let next = old
        .wrapping_mul(6364136223846793005)
        .wrapping_add(increment);
    let rot = (old >> 59) as u32;
    let xsh = (((old >> 18) ^ old) >> 27) as u32;
    (next, xsh.rotate_right(rot))
}

fn main() {
    let mut rng = Pcg32::new(42, 54);
    // rand_pcg's test_lcg64xsh32_reference, seed 42 and stream 54.
    for expected in [
        0xa15c02b7, 0x7b47f409, 0xba1d3330, 0x83d2f293, 0xbfa4784b, 0xcbed606e,
    ] {
        assert_eq!(rng.next_u32(), expected);
    }
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (s, i) = line.split_once(' ').unwrap();
        let (state, increment) = (s.parse().unwrap(), i.parse().unwrap());
        let result = step(state, increment);
        assert_eq!(result, reference(state, increment));
        println!("{} {}", result.0, result.1);
    }
}
