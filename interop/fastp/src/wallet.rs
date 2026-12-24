//! Public wallet data only. All key and chain bytes below are public inputs.
use super::{EMPTY, Item, compressed, transcript};
use fastp::{Claim, Extra, Point, Work};

/// Validated packed66 public key. The packed bytes, including parity,
/// remain part of every challenge even when reusing the decoded point.
pub struct PublicKey<'a> {
    bytes: &'a [u8; 66],
    pub(super) point: Point<66>,
}

impl<'a> PublicKey<'a> {
    /// Check the encoding, field bound and curve membership once.
    pub fn parse(curve: &Extra<'_, 66>, work: &mut Work, raw: &'a [u8]) -> Option<Self> {
        let bytes: &[u8; 66] = raw.try_into().ok()?;
        let mut sec = [0; 67];
        if !compressed(bytes, &mut sec) {
            return None;
        }
        let mut point = [EMPTY];
        curve.decompress(work, &mut point, &sec).ok()?;
        Some(Self {
            bytes,
            point: point[0],
        })
    }

    /// The original, canonical v4 public key.
    pub fn as_bytes(&self) -> &[u8; 66] {
        self.bytes
    }

    /// Draft-4 HD identifier. This excludes the chain code.
    pub fn identifier(&self) -> [u8; 32] {
        transcript::identifier(self.bytes)
    }

    /// Verify using the decoded key. The commitment is always decoded afresh.
    pub fn verify(
        &self,
        curve: &Extra<'_, 66>,
        work: &mut Work,
        message: &[u8],
        signature: &[u8],
    ) -> bool {
        if signature.len() != 132 {
            return false;
        }
        let Some(r) = PublicKey::parse(curve, work, &signature[..66]) else {
            return false;
        };
        let item = Item {
            public: self.bytes,
            message,
            signature,
        };
        item.check(curve, work, self.point, r.point)
    }
}

/// A borrowed 146-byte, public v4 HD envelope. Parsing checks its format.
/// Establish trust in the parent through an independent channel.
pub struct PublicNode<'a> {
    bytes: &'a [u8; 146],
    key: PublicKey<'a>,
}

pub(super) fn header(raw: &[u8; 146]) -> bool {
    &raw[..7] == b"P521\x04\x01\x01" && (raw[7] != 0 || raw[8..16] == [0; 8])
}

pub(super) fn follows(parent_depth: u8, depth: u8, index: u32, requested: u32) -> bool {
    requested < (1 << 31) && index == requested && parent_depth.checked_add(1) == Some(depth)
}

pub(super) fn child_bytes(
    depth: u8,
    fingerprint: &[u8; 32],
    index: u32,
    chain: &[u8; 64],
    point: &Point<66>,
) -> Option<[u8; 146]> {
    if index >= 1 << 31 {
        return None;
    }
    let mut out = [0; 146];
    out[..7].copy_from_slice(b"P521\x04\x01\x01");
    out[7] = depth.checked_add(1)?;
    out[8..12].copy_from_slice(&fingerprint[..4]);
    out[12..16].copy_from_slice(&index.to_be_bytes());
    out[16..80].copy_from_slice(chain);
    out[80..].copy_from_slice(&point.0[0]);
    out[80] |= (point.0[1][65] & 1) << 7;
    Some(out)
}

impl<'a> PublicNode<'a> {
    /// Reject private envelopes, other profiles, invalid root metadata and invalid keys.
    pub fn parse(curve: &Extra<'_, 66>, work: &mut Work, raw: &'a [u8]) -> Option<Self> {
        let bytes: &[u8; 146] = raw.try_into().ok()?;
        if !header(bytes) {
            return None;
        }
        let key = PublicKey::parse(curve, work, &bytes[80..])?;
        Some(Self { bytes, key })
    }

    /// Public key for this node.
    pub fn key(&self) -> &PublicKey<'a> {
        &self.key
    }

    /// Exact envelope, including the origin and chain code.
    pub fn as_bytes(&self) -> &[u8; 146] {
        self.bytes
    }

    /// Depth recorded in the envelope.
    pub fn depth(&self) -> u8 {
        self.bytes[7]
    }

    /// Child number, including any hardened bit.
    pub fn index(&self) -> u32 {
        u32::from_be_bytes(self.bytes[12..16].try_into().unwrap())
    }

    /// Chain code used for public derivation.
    pub fn chain(&self) -> &[u8; 64] {
        self.bytes[16..80].try_into().unwrap()
    }

    /// Derive a public v4 envelope at exactly this non-hardened index.
    /// Returns None for hardened indices, depth overflow or an invalid sum.
    /// Parse the returned bytes to continue down a watch-only path.
    pub fn derive_child(
        &self,
        curve: &Extra<'_, 66>,
        work: &mut Work,
        index: u32,
    ) -> Option<[u8; 146]> {
        if index >= 1 << 31 || self.depth() == u8::MAX {
            return None;
        }
        let (tweak, chain) = transcript::normal(self.chain(), self.key.bytes, index);
        let point = curve.add_public_tweak(work, &self.key.point, &tweak).ok()?;
        child_bytes(self.depth(), &self.key.identifier(), index, &chain, &point)
    }

    /// Check a supplied non-hardened child at the caller's requested index.
    /// Validates the origin, chain code and full point. This neither derives
    /// a missing child nor authenticates the parent itself.
    pub fn verify_child(
        &self,
        curve: &Extra<'_, 66>,
        work: &mut Work,
        index: u32,
        child: &PublicNode<'_>,
    ) -> bool {
        if !follows(self.depth(), child.depth(), child.index(), index)
            || child.bytes[8..12] != self.key.identifier()[..4]
        {
            return false;
        }
        let (tweak, chain) = transcript::normal(self.chain(), self.key.bytes, index);
        if child.chain() != &chain {
            return false;
        }
        // check_claim checks sG = R + hP. With h = n-1 this checks
        // tG = child - parent, including the zero-tweak case.
        let mut minus_one = transcript::ORDER;
        minus_one[65] -= 1;
        curve
            .check_claim(
                work,
                &Claim {
                    key: self.key.point,
                    r: child.key.point,
                    h: minus_one,
                    s: tweak,
                },
            )
            .is_ok()
    }
}
