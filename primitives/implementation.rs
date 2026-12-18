#[inline(always)]
pub fn fold_slice<E, S, F: Fn(S, &E) -> S>(xs: &[E], mut state: S, step: F) -> S {
    let mut i = 0;
    while i < xs.len() {
        state = step(state, &xs[i]);
        i += 1;
    }
    state
}

#[inline(always)]
pub fn all_slice<E, F: Fn(&E) -> bool>(xs: &[E], test: F) -> bool {
    let mut i = 0;
    while i < xs.len() {
        if !test(&xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[inline(always)]
pub fn view<E>(xs: &Vec<E>) -> &[E] {
    xs
}

#[inline(always)]
pub fn try_fold_slice<E, S, X, F: Fn(S, &E) -> Result<S, X>>(
    xs: &[E],
    mut state: S,
    step: F,
) -> Result<S, X> {
    let mut i = 0;
    while i < xs.len() {
        match step(state, &xs[i]) {
            Ok(next) => state = next,
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(state)
}

#[inline(always)]
pub fn bounded_loop<S, X, F: Fn(S) -> Result<S, X>>(
    mut limit: u16,
    mut state: S,
    step: F,
) -> Result<S, X> {
    while limit != 0 {
        match step(state) {
            Ok(next) => state = next,
            Err(exit) => return Err(exit),
        }
        limit -= 1;
    }
    Ok(state)
}

#[inline(always)]
pub fn split_first(xs: &[u8]) -> Option<(u8, &[u8])> {
    if xs.is_empty() {
        None
    } else {
        Some((xs[0], &xs[1..]))
    }
}

#[inline(always)]
pub fn bounded_view(xs: &[u8], offset: u16, length: u16) -> Option<&[u8]> {
    let start = offset as usize;
    let count = length as usize;
    if start > xs.len() || count > xs.len() - start {
        return None;
    }
    Some(&xs[start..start + count])
}

#[inline(always)]
pub fn length8(xs: &[u8]) -> Option<u8> {
    if xs.len() < 256 {
        Some(xs.len() as u8)
    } else {
        None
    }
}
/// A checked narrowing of the slice length.
#[inline(always)]
pub fn length16(xs: &[u8]) -> Option<u16> {
    if xs.len() < 65536 {
        Some(xs.len() as u16)
    } else {
        None
    }
}

/// Exact on the supported 32- and 64-bit Rust targets.
#[inline(always)]
pub fn length64(xs: &[u8]) -> u64 {
    xs.len() as u64
}

#[inline(always)]
pub fn wrapping_add8(a: u8, b: u8) -> u8 {
    a.wrapping_add(b)
}
#[inline(always)]
pub fn wrapping_sub8(a: u8, b: u8) -> u8 {
    a.wrapping_sub(b)
}
#[inline(always)]
pub fn wrapping_add16(a: u16, b: u16) -> u16 {
    a.wrapping_add(b)
}
#[inline(always)]
pub fn wrapping_sub16(a: u16, b: u16) -> u16 {
    a.wrapping_sub(b)
}
#[inline(always)]
pub fn checked_add8(a: u8, b: u8) -> Option<u8> {
    a.checked_add(b)
}
#[inline(always)]
pub fn checked_add16(a: u16, b: u16) -> Option<u16> {
    a.checked_add(b)
}
#[inline(always)]
pub fn lt8(a: u8, b: u8) -> bool {
    a < b
}
#[inline(always)]
pub fn eq8(a: u8, b: u8) -> bool {
    a == b
}
#[inline(always)]
pub fn eq16(a: u16, b: u16) -> bool {
    a == b
}

#[inline(always)]
pub fn widen8(a: u8) -> u16 {
    u16::from(a)
}
#[inline(always)]
pub fn low8(a: u16) -> u8 {
    a as u8
}

#[derive(Debug, PartialEq, Eq)]
pub enum WriteStatus {
    Invalid,
    TooSmall { required: u128 },
    Written(usize),
}

// The caller reserves space for both segments before the first store.
fn append_bytes(out: &mut [u8], mut cursor: usize, bytes: &[u8]) -> usize {
    let mut i = 0;
    while i < bytes.len() {
        out[cursor] = bytes[i];
        cursor += 1;
        i += 1;
    }
    cursor
}

/// Write an optional fixed header and borrowed body into caller-owned storage.
/// Even the sum of two usize lengths fits in u128 on supported Rust targets.
pub fn write_segments<const N: usize>(
    out: &mut [u8],
    segments: Option<([u8; N], &[u8])>,
) -> WriteStatus {
    let Some((header, body)) = segments else {
        return WriteStatus::Invalid;
    };
    let required = N as u128 + body.len() as u128;
    if required > out.len() as u128 {
        return WriteStatus::TooSmall { required };
    }
    let cursor = append_bytes(out, 0, &header);
    WriteStatus::Written(append_bytes(out, cursor, body))
}
