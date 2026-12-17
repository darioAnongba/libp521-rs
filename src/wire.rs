// Byte rearrangements only. Callers validate field elements and curve membership.
pub(crate) fn compressed(packed: &[u8; 66]) -> Option<[u8; 67]> {
    if packed[0] & 0x7e != 0 {
        return None;
    }
    let mut sec = [0; 67];
    sec[0] = 2 | (packed[0] >> 7);
    sec[1..].copy_from_slice(packed);
    sec[1] &= 1;
    Some(sec)
}

pub(crate) fn packed(sec: &[u8; 67]) -> Option<[u8; 66]> {
    if !matches!(sec[0], 2 | 3) || sec[1] > 1 {
        return None;
    }
    let mut out = [0; 66];
    out.copy_from_slice(&sec[1..]);
    out[0] |= (sec[0] & 1) << 7;
    Some(out)
}
