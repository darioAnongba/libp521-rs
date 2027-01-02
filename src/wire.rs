//! Typed byte encodings specified by `bip-schnorr-secp521r1` and SEC 1
//! compressed point conversions.
//!
//! Header byte layout: `000 [has_s:4] [has_p:3] [s_520:2] [y_0:1] [x_520:0]`
//! - Public key (66 bytes): `0x08..=0x0B` (`has_p = 1`)
//! - Secret key (66 bytes): `0x10` or `0x14` (`has_s = 1`)
//! - Signature (131 bytes): `0x18..=0x1F` (`has_s = 1, has_p = 1`)

use crate::scalar_bytes::{canonical_field, canonical_scalar, valid_secret};
use crate::{Error, Result};

/// Encode an affine point `(x, y)` into the 66-byte typed format (`0x08..=0x0B`).
pub(crate) fn encode_point(x: &[u8; 66], y: &[u8; 66]) -> [u8; 66] {
    let mut out = [0u8; 66];
    let x_520 = x[0] & 1;
    let y_0 = y[65] & 1;
    out[0] = 0x08 | (y_0 << 1) | x_520;
    out[1..].copy_from_slice(&x[1..]);
    out
}

/// Convert a 66-byte typed public key (`0x08..=0x0B`) into a 67-byte SEC 1
/// compressed point (`0x02`/`0x03 || x_520 || x[1..66]`).
pub(crate) fn typed_point_to_sec1(bytes: &[u8; 66]) -> Result<[u8; 67]> {
    let h = bytes[0];
    if !(0x08..=0x0b).contains(&h) {
        return Err(Error::Point);
    }
    let mut x = [0u8; 66];
    x[0] = h & 1;
    x[1..].copy_from_slice(&bytes[1..]);
    if !canonical_field(&x) {
        return Err(Error::Point);
    }
    let mut sec = [0u8; 67];
    sec[0] = 2 | ((h >> 1) & 1);
    sec[1..].copy_from_slice(&x);
    Ok(sec)
}

/// Validate a 67-byte SEC 1 compressed point header and x-coordinate range.
pub(crate) fn validate_sec1_header(sec: &[u8; 67]) -> Result<()> {
    if !matches!(sec[0], 2 | 3) || sec[1] > 1 {
        return Err(Error::Point);
    }
    let mut x = [0u8; 66];
    x.copy_from_slice(&sec[1..]);
    if !canonical_field(&x) {
        return Err(Error::Point);
    }
    Ok(())
}

/// Encode an affine point `(x, y)` into 67-byte SEC 1 compressed form.
pub(crate) fn encode_sec1(x: &[u8; 66], y: &[u8; 66]) -> [u8; 67] {
    let mut sec = [0u8; 67];
    sec[0] = 2 | (y[65] & 1);
    sec[1..].copy_from_slice(x);
    sec
}

/// Encode a canonical secret scalar (`0 < d < n`) into the 66-byte typed format (`0x10` or `0x14`).
/// Never branches on secret bits.
pub(crate) fn encode_secret(raw: &[u8; 66]) -> [u8; 66] {
    let mut out = [0u8; 66];
    out[0] = 0x10 | ((raw[0] & 1) << 2);
    out[1..].copy_from_slice(&raw[1..]);
    out
}

/// Decode a 66-byte typed secret key (`0x10` or `0x14`) into a raw big-endian scalar.
/// Constant-time in the scalar value.
pub(crate) fn decode_secret(bytes: &[u8; 66]) -> Result<[u8; 66]> {
    let h = bytes[0];
    // Header must have bit 4 set, bits 7..5, 3, 1, 0 clear -> h & !0x04 == 0x10.
    // Force bitwise evaluation before combining so LLVM cannot short-circuit on
    // the secret header byte prior to declassifying the combined validity bit.
    let header_ok = u8::from(core::hint::black_box(h & !0x04) == 0x10);
    let mut raw = [0u8; 66];
    raw[0] = (h >> 2) & 1;
    raw[1..].copy_from_slice(&bytes[1..]);
    let scalar_ok = u8::from(valid_secret(&raw));
    let valid = (core::hint::black_box(header_ok) & core::hint::black_box(scalar_ok)) != 0;
    #[cfg(secp521r1_ct)]
    let valid = ct_probe::public(valid);
    if !valid {
        return Err(Error::Scalar);
    }
    Ok(raw)
}

/// Encode a typed signature `sig_to_bytes(R, s)` (131 bytes, header `0x18..=0x1F`).
/// Never branches on the secret response bit `s_520`.
pub(crate) fn encode_signature(r_typed: &[u8; 66], s_raw: &[u8; 66]) -> [u8; 131] {
    let mut sig = [0u8; 131];
    sig[0] = r_typed[0] | 0x10 | ((s_raw[0] & 1) << 2);
    sig[1..66].copy_from_slice(&r_typed[1..]);
    sig[66..131].copy_from_slice(&s_raw[1..]);
    sig
}

/// Parsed fields of a 131-byte `bip-schnorr-secp521r1` signature (before checking
/// curve membership of `x(R)`).
pub(crate) struct DecodedSig {
    pub r_typed: [u8; 66],
    pub x_r: [u8; 66],
    pub y_r_odd: bool,
    pub s_raw: [u8; 66],
}

/// Validate a 131-byte signature header (`0x18..=0x1F`), `x(R) < p`, and `0 <= s < n`.
pub(crate) fn decode_signature(sig: &[u8; 131]) -> Result<DecodedSig> {
    let h = sig[0];
    // Keep the bitmask explicit so LLVM cannot turn `(h & !0x07) == 0x18` into
    // an arithmetic range check that carries `s_520` (bit 2) into upper bits.
    let header_ok = core::hint::black_box(h & !0x07) == 0x18;
    if !header_ok {
        return Err(Error::Signature);
    }
    let mut r_typed = [0u8; 66];
    r_typed[0] = h & 0x0b;
    r_typed[1..].copy_from_slice(&sig[1..66]);

    let mut x_r = [0u8; 66];
    x_r[0] = h & 1;
    x_r[1..].copy_from_slice(&sig[1..66]);
    if !canonical_field(&x_r) {
        return Err(Error::Point);
    }

    let mut s_raw = [0u8; 66];
    s_raw[0] = (h >> 2) & 1;
    s_raw[1..].copy_from_slice(&sig[66..131]);
    let s_ok = canonical_scalar(&s_raw);
    #[cfg(secp521r1_ct)]
    let s_ok = ct_probe::public(s_ok);
    if !s_ok {
        return Err(Error::Scalar);
    }

    Ok(DecodedSig {
        r_typed,
        x_r,
        y_r_odd: ((h >> 1) & 1) == 1,
        s_raw,
    })
}

/// Legacy v6 packed point and 146-byte HD envelope helpers for the opt-in `hd` feature
/// (matches Go `Roasbeef/libp521` `bip32` derivation & envelope layout).
#[cfg(feature = "hd")]
pub(crate) mod hd_wire {
    /// Profile version byte in the 146-byte HD envelope (`libp521/v6`).
    pub(crate) const HD_ENVELOPE_VERSION: u8 = 6;

    /// Encode an affine point `(x, y)` in legacy v6 packed form (`bit 7 = y_0`, `bit 0 = x_520`).
    pub(crate) fn encode_v6_packed(x: &[u8; 66], y: &[u8; 66]) -> [u8; 66] {
        let mut out = [0u8; 66];
        out[0] = ((y[65] & 1) << 7) | (x[0] & 1);
        out[1..].copy_from_slice(&x[1..]);
        out
    }

    /// Convert a legacy v6 packed point (`bit 7 = y_0`, `bit 0 = x_520`) to 67-byte SEC 1.
    pub(crate) fn v6_packed_to_sec1(packed: &[u8; 66]) -> Option<[u8; 67]> {
        if packed[0] & 0x7e != 0 {
            return None;
        }
        let mut sec = [0u8; 67];
        sec[0] = 2 | (packed[0] >> 7);
        sec[1] = packed[0] & 1;
        sec[2..].copy_from_slice(&packed[1..]);
        Some(sec)
    }

    #[derive(Clone, Copy, Default, Debug, Eq, PartialEq)]
    pub(crate) struct Origin {
        pub depth: u8,
        pub parent: [u8; 4],
        pub index: u32,
    }

    impl Origin {
        pub fn next(self, parent: [u8; 4], index: u32) -> Option<Self> {
            Some(Self {
                depth: self.depth.checked_add(1)?,
                parent,
                index,
            })
        }

        pub fn encode(self, public: bool) -> [u8; 16] {
            let mut out = [0u8; 16];
            out[..4].copy_from_slice(b"P521");
            out[4] = HD_ENVELOPE_VERSION;
            out[5] = 1;
            out[6] = u8::from(public);
            out[7] = self.depth;
            out[8..12].copy_from_slice(&self.parent);
            out[12..].copy_from_slice(&self.index.to_be_bytes());
            out
        }

        pub fn decode(raw: &[u8; 16], public: bool) -> Option<Self> {
            if &raw[..4] != b"P521"
                || raw[4] != HD_ENVELOPE_VERSION
                || raw[5] != 1
                || raw[6] != u8::from(public)
            {
                return None;
            }
            let depth = raw[7];
            let parent = raw[8..12].try_into().unwrap();
            let index = u32::from_be_bytes(raw[12..].try_into().unwrap());
            if depth == 0 && (parent != [0; 4] || index != 0) {
                return None;
            }
            Some(Self {
                depth,
                parent,
                index,
            })
        }
    }

    pub(crate) struct Envelope<'a> {
        pub origin: Origin,
        pub chain: &'a [u8; 64],
        pub key: &'a [u8; 66],
    }

    impl<'a> Envelope<'a> {
        pub fn decode(raw: &'a [u8; 146], public: bool) -> Option<Self> {
            Some(Self {
                origin: Origin::decode(raw[..16].try_into().unwrap(), public)?,
                chain: raw[16..80].try_into().unwrap(),
                key: raw[80..].try_into().unwrap(),
            })
        }

        pub fn write(&self, out: &mut [u8; 146], public: bool) {
            out[..16].copy_from_slice(&self.origin.encode(public));
            out[16..80].copy_from_slice(self.chain);
            out[80..].copy_from_slice(self.key);
        }
    }
}
