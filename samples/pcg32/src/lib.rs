#![forbid(unsafe_code)]
::iso_primitives::checked_module!(mod kernel);
pub use kernel::step;

pub struct Pcg32 {
    state: u64,
    increment: u64,
}

impl Pcg32 {
    pub fn new(seed: u64, stream: u64) -> Self {
        let increment = (stream << 1) | 1;
        let state = step(seed.wrapping_add(increment), increment).0;
        Self { state, increment }
    }

    pub fn next_u32(&mut self) -> u32 {
        let (next, output) = step(self.state, self.increment);
        self.state = next;
        output
    }
}
