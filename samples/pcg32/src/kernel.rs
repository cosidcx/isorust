// Adapted from rand_pcg 0.10.2, pcg64.rs (MIT, see LICENSE-MIT).
pub fn step(state: u64, increment: u64) -> (u64, u32) {
    let next: u64 = state
        .wrapping_mul(6364136223846793005u64)
        .wrapping_add(increment);
    let rot: u32 = state.wrapping_shr(59u32) as u32;
    let xsh: u32 = (state.wrapping_shr(18u32) ^ state).wrapping_shr(27u32) as u32;
    (next, xsh.rotate_right(rot))
}
