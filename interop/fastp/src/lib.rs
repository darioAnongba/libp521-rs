//! Experimental Hashstone v4 signatures and HD wallet operations. Synthetic inputs only.
#![no_std]
#![forbid(unsafe_code)]

pub mod adaptor;
pub mod musig2;
#[cfg(kani)]
mod proofs;
mod signing;
mod transcript;
mod wallet;

pub use rand_core;
pub use signing::{PrivateNode, SigningKey};
pub use wallet::{PublicKey, PublicNode};

pub use fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, Extra, P521, Secret, Work};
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

/// One independent v4 signature, with the original message and packed key.
#[derive(Clone, Copy)]
pub struct Item<'a> {
    /// The 66-byte packed public key.
    pub public: &'a [u8],
    /// The original message, possibly empty.
    pub message: &'a [u8],
    /// The 132-byte signature without a transaction hash type.
    pub signature: &'a [u8],
}

const EMPTY: Point<66> = Point([[0; 66]; 2]);
const GROUP: usize = 8;

impl Item<'_> {
    fn encode(&self, pair: &mut [[u8; 67]; 2]) -> bool {
        self.public.len() == 66
            && self.signature.len() == 132
            && compressed(self.public, &mut pair[0])
            && compressed(&self.signature[..66], &mut pair[1])
    }

    // Call only after checking the lengths and decoding the two points.
    fn check(&self, curve: &Extra<'_, 66>, work: &mut Work, key: Point<66>, r: Point<66>) -> bool {
        // check_claim rejects s >= n. Only the public challenge is reduced.
        let claim = Claim {
            key,
            r,
            h: transcript::challenge(&self.signature[..66], self.public, self.message),
            s: self.signature[66..].try_into().unwrap(),
        };
        curve.check_claim(work, &claim).is_ok()
    }

    fn single(&self, curve: &Extra<'_, 66>, work: &mut Work) -> bool {
        let mut pair = [[0; 67]; 2];
        let mut points = [EMPTY; 2];
        self.encode(&mut pair)
            && curve
                .decompress(work, &mut points, pair.as_flattened())
                .is_ok()
            && self.check(curve, work, points[0], points[1])
    }
}

/// Verify one signature, with no transaction hash type byte.
/// Initialize the curve and its extension once and reuse the workspace.
pub fn verify(
    curve: &Extra<'_, 66>,
    work: &mut Work,
    public: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    Item {
        public,
        message,
        signature,
    }
    .single(curve, work)
}

/// Verify independent signatures in input order, returning true only if
/// the input is nonempty and every signature passes. Writes every verdict,
/// even after an invalid signature. A length mismatch clears all outputs
/// and returns false. No random coefficients or heap allocation are used.
///
/// Each group shares only the decompression call. If a point fails to
/// decode, retry that group individually to preserve the other verdicts.
#[must_use]
pub fn verify_many(
    curve: &Extra<'_, 66>,
    work: &mut Work,
    items: &[Item<'_>],
    results: &mut [bool],
) -> bool {
    if items.is_empty() || items.len() != results.len() {
        results.fill(false);
        return false;
    }
    for (group, out) in items.chunks(GROUP).zip(results.chunks_mut(GROUP)) {
        if let [one] = group {
            out[0] = one.single(curve, work);
            continue;
        }
        let mut pairs = [[[0; 67]; 2]; GROUP];
        let mut points = [[EMPTY; 2]; GROUP];
        let pairs = &mut pairs[..group.len()];
        let points = &mut points[..group.len()];
        let ready = group
            .iter()
            .zip(pairs.iter_mut())
            .all(|(item, dst)| item.encode(dst))
            && curve
                .decompress(
                    work,
                    points.as_flattened_mut(),
                    pairs.as_flattened().as_flattened(),
                )
                .is_ok();
        for ((item, pair), verdict) in group.iter().zip(points).zip(out) {
            *verdict = if ready {
                item.check(curve, work, pair[0], pair[1])
            } else {
                item.single(curve, work)
            };
        }
    }
    results.iter().all(|&valid| valid)
}
