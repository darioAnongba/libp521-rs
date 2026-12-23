//! Experimental Hashstone v4 verification. Public inputs only.
#![no_std]
#![forbid(unsafe_code)]

#[cfg(kani)]
mod proofs;
mod transcript;

pub use fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, Extra, P521, Work};
use fastp::{Claim, Point};

/// Load a packed66 point into the SEC1 representation used by fastp.
/// Decompression later checks the field range and curve membership.
fn compressed(input: &[u8], dst: &mut [u8; 67]) -> bool {
    if input[0] & 0x7e != 0 {
        return false;
    }
    dst[0] = 2 | (input[0] >> 7);
    dst[1..].copy_from_slice(input);
    dst[1] &= 1;
    true
}

/// Verify one signature. Supply a packed key, the original message and the
/// 132-byte signature after removing any transaction hash type byte.
/// Initialize the curve and its extension once and reuse the workspace.
pub fn verify(
    curve: &Extra<'_, 66>,
    work: &mut Work,
    public: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    if public.len() != 66 || signature.len() != 132 {
        return false;
    }
    let (r, response) = signature.split_at(66);
    let mut encoded = [[0u8; 67]; 2];
    if !compressed(public, &mut encoded[0]) || !compressed(r, &mut encoded[1]) {
        return false;
    }
    let mut points = [Point([[0; 66]; 2]); 2];
    if curve
        .decompress(work, &mut points, encoded.as_flattened())
        .is_err()
    {
        return false;
    }
    // check_claim rejects s >= n. Only the public challenge is reduced.
    let claim = Claim {
        key: points[0],
        r: points[1],
        h: transcript::challenge(r, public, message),
        s: response.try_into().unwrap(),
    };
    curve.check_claim(work, &claim).is_ok()
}
