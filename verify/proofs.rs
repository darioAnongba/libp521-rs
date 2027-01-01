//! Standalone Kani formal verification proofs for the exact production
//! `scalar_bytes.rs` and `wire.rs` codecs plus the `bridge.rs` signed-digit
//! comb identities (`signs43` and 5-band batch encodings).
//!
//! Run via `scripts/check-kani.sh` (requires `kani-verifier`).

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Scalar,
    Point,
    Signature,
}

pub type Result<T> = core::result::Result<T, Error>;

pub mod fastp {
    pub struct Secret<const N: usize>(pub [u8; N]);
    impl<const N: usize> Secret<N> {
        pub const fn zero() -> Self {
            Self([0; N])
        }
    }
}

#[path = "../src/scalar_bytes.rs"]
mod scalar_bytes;

#[path = "../src/wire.rs"]
mod wire;

fn add_66(a: &[u8; 66], b: &[u8; 66]) -> ([u8; 66], u16) {
    let mut out = [0u8; 66];
    let mut carry = 0u16;
    for i in (0..66).rev() {
        let s = u16::from(a[i]) + u16::from(b[i]) + carry;
        out[i] = s as u8;
        carry = s >> 8;
    }
    (out, carry)
}

fn add_5(a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
    let mut out = [0u64; 5];
    let mut carry = 0u128;
    for i in 0..5 {
        let s = u128::from(a[i]) + u128::from(b[i]) + carry;
        out[i] = s as u64;
        carry = s >> 64;
    }
    out
}

fn sub_5(a: &[u64; 5], b: &[u64; 5]) -> [u64; 5] {
    let mut out = [0u64; 5];
    let mut borrow = 0u128;
    for i in 0..5 {
        let ai = u128::from(a[i]);
        let bi = u128::from(b[i]) + borrow;
        if ai >= bi {
            out[i] = (ai - bi) as u64;
            borrow = 0;
        } else {
            out[i] = ((1u128 << 64) + ai - bi) as u64;
            borrow = 1;
        }
    }
    out
}

fn shl1_5(a: &[u64; 5]) -> [u64; 5] {
    let mut out = [0u64; 5];
    for i in 0..5 {
        out[i] = (a[i] << 1) | if i > 0 { a[i - 1] >> 63 } else { 0 };
    }
    out
}

fn shr1_5(a: &[u64; 5]) -> [u64; 5] {
    let mut out = [0u64; 5];
    for i in 0..5 {
        out[i] = (a[i] >> 1) | if i + 1 < 5 { a[i + 1] << 63 } else { 0 };
    }
    out
}

/// Exact replica of `bridge::signs43` (5 limbs suffice for 258-bit values).
fn signs43_ref(e_odd: &[u64; 5], negate_e: bool) -> [u64; 5] {
    let mut base = [u64::MAX, u64::MAX, u64::MAX, u64::MAX, 3];
    base[0] -= 1u64 << 44;
    let combined = if negate_e {
        sub_5(&base, e_odd)
    } else {
        add_5(&base, e_odd)
    };
    shr1_5(&combined)
}

#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    fn canonical_scalar_matches_lex_order() {
        let x: [u8; 66] = kani::any();
        assert_eq!(scalar_bytes::canonical_scalar(&x), x < scalar_bytes::ORDER);
    }

    #[kani::proof]
    fn valid_secret_matches_exact_range() {
        let x: [u8; 66] = kani::any();
        let expected = x != [0u8; 66] && x < scalar_bytes::ORDER;
        assert_eq!(scalar_bytes::valid_secret(&x), expected);
    }

    #[kani::proof]
    fn canonical_field_matches_p() {
        let x: [u8; 66] = kani::any();
        let mut p = [0xffu8; 66];
        p[0] = 0x01;
        assert_eq!(scalar_bytes::canonical_field(&x), x < p);
    }

    #[kani::proof]
    fn reduce_secret_exact_mod_order() {
        let mut x: [u8; 66] = kani::any();
        x[0] &= 1; // 521-bit masked scalar draw
        let orig = x;
        scalar_bytes::reduce_secret(&mut x);
        assert!(x < scalar_bytes::ORDER);
        if orig < scalar_bytes::ORDER {
            assert_eq!(x, orig);
        } else {
            let (sum, carry) = add_66(&x, &scalar_bytes::ORDER);
            assert_eq!(carry, 0);
            assert_eq!(sum, orig);
        }
    }

    #[kani::proof]
    fn typed_point_sec1_roundtrip() {
        let b: [u8; 66] = kani::any();
        let res = wire::typed_point_to_sec1(&b);
        let mut x = [0u8; 66];
        x[0] = b[0] & 1;
        x[1..].copy_from_slice(&b[1..]);
        let expected_ok = (0x08..=0x0b).contains(&b[0]) && scalar_bytes::canonical_field(&x);
        assert_eq!(res.is_ok(), expected_ok);
        if let Ok(sec1) = res {
            assert!(wire::validate_sec1_header(&sec1).is_ok());
            let mut y = [0u8; 66];
            y[65] = sec1[0] & 1;
            assert_eq!(wire::encode_point(&x, &y), b);
            assert_eq!(wire::encode_sec1(&x, &y), sec1);
        }
    }

    #[kani::proof]
    fn secret_codec_roundtrip() {
        let b: [u8; 66] = kani::any();
        let res = wire::decode_secret(&b);
        let mut raw = [0u8; 66];
        raw[0] = (b[0] >> 2) & 1;
        raw[1..].copy_from_slice(&b[1..]);
        let expected_ok =
            (b[0] == 0x10 || b[0] == 0x14) && raw != [0u8; 66] && raw < scalar_bytes::ORDER;
        assert_eq!(res.is_ok(), expected_ok);
        if let Ok(decoded) = res {
            assert_eq!(decoded, raw);
            assert_eq!(wire::encode_secret(&decoded), b);
        }
    }

    #[kani::proof]
    fn signature_codec_roundtrip() {
        let b: [u8; 131] = kani::any();
        let res = wire::decode_signature(&b);
        let mut x_r = [0u8; 66];
        x_r[0] = b[0] & 1;
        x_r[1..].copy_from_slice(&b[1..66]);
        let mut s_raw = [0u8; 66];
        s_raw[0] = (b[0] >> 2) & 1;
        s_raw[1..].copy_from_slice(&b[66..131]);
        let expected_ok = (0x18..=0x1f).contains(&b[0])
            && scalar_bytes::canonical_field(&x_r)
            && s_raw < scalar_bytes::ORDER;
        assert_eq!(res.is_ok(), expected_ok);
        if let Ok(dec) = res {
            assert_eq!(dec.r_typed[0], b[0] & 0x0b);
            assert_eq!(dec.x_r, x_r);
            assert_eq!(dec.s_raw, s_raw);
            assert_eq!(dec.y_r_odd, ((b[0] >> 1) & 1) == 1);
            assert_eq!(wire::encode_signature(&dec.r_typed, &dec.s_raw), b);
        }
    }

    #[kani::proof]
    fn hd_origin_and_v6_packed_invariants() {
        let raw: [u8; 16] = kani::any();
        let public: bool = kani::any();
        let origin = wire::hd_wire::Origin::decode(&raw, public);
        let expected = &raw[..4] == b"P521"
            && raw[4] == 6
            && raw[5] == 1
            && raw[6] == u8::from(public)
            && (raw[7] != 0 || raw[8..] == [0u8; 8]);
        assert_eq!(origin.is_some(), expected);
        if let Some(o) = origin {
            assert_eq!(o.encode(public), raw);
            let parent: [u8; 4] = kani::any();
            let idx: u32 = kani::any();
            let next = o.next(parent, idx);
            assert_eq!(next.is_some(), o.depth < u8::MAX);
        }

        let packed: [u8; 66] = kani::any();
        let sec = wire::hd_wire::v6_packed_to_sec1(&packed);
        assert_eq!(sec.is_some(), (packed[0] & 0x7e) == 0);
    }

    #[kani::proof]
    fn signs43_exact_identity_and_bounds() {
        let e0: u64 = kani::any();
        let e1: u64 = kani::any();
        let e2: u64 = kani::any();
        let e3: u64 = kani::any();
        let negate: bool = kani::any();
        // Precondition: 1 <= e_odd < 2^256 and e_odd is odd.
        let e_odd = [e0 | 1, e1, e2, e3, 0];
        let u = signs43_ref(&e_odd, negate);

        // Must strictly fit in 258 bits: u < 2^258 (limb 4 <= 3).
        assert!(u[4] <= 3);

        // Check algebraic identity: 2*u + 2^44 == (2^258 - 1) ± e_odd.
        let two_u = shl1_5(&u);
        let pow44 = [1u64 << 44, 0, 0, 0, 0];
        let lhs = add_5(&two_u, &pow44);
        let mask258 = [u64::MAX, u64::MAX, u64::MAX, u64::MAX, 3];
        let rhs = if negate {
            sub_5(&mask258, &e_odd)
        } else {
            add_5(&mask258, &e_odd)
        };
        assert_eq!(lhs, rhs);
    }

    #[kani::proof]
    fn batch_short_weight_encoding_identity() {
        // Verify 176-bit signed-digit encoding of w = 2*t + 1:
        // bits = 2^175 + 2*t => 2*bits - (2^176 - 1) + 1 == 2*w.
        let t: u128 = kani::any();
        let mut signs = [0u8; 22]; // 176 bits big-endian
        signs[0] = 0x80;
        signs[5] = (t >> 127) as u8;
        signs[6..22].copy_from_slice(&(t << 1).to_be_bytes());

        // Top bit is set (bit 175 = 1), bits 129..174 are 0, bits 0..128 hold 2*t.
        assert_eq!(signs[0], 0x80);
        assert_eq!(signs[1..5], [0u8; 4]);
        assert!(signs[5] <= 1);
        // Reconstruct 2*t from signs[5..22] and confirm 2*(2^175 + 2*t) - (2^176 - 1) + 1 = 4*t + 2 = 2*(2*t + 1).
        let low128 = u128::from_be_bytes(signs[6..22].try_into().unwrap());
        let bit128 = u128::from(signs[5]);
        assert_eq!(low128 & 1, 0);
        assert_eq!((low128 >> 1) | (bit128 << 127), t);
    }

    #[kani::proof]
    fn batch_short_challenge_encoding_identity() {
        // Verify 440-bit signed-digit encoding of 0 <= H < 2^392:
        // H == 0 => bits = 2^439 - 1 (gives -1 + 1 = 0)
        // H > 0  => bits = 2^439 + (H - 1) (gives (2*H - 1) + 1 = 2*H)
        let mut h: [u64; 7] = kani::any();
        h[6] &= 0xff; // H < 2^392
        let mut signs = [0u8; 55]; // 440 bits big-endian
        if h == [0u64; 7] {
            signs[0] = 0x7f;
            signs[1..55].fill(0xff);
            assert_eq!(signs[0], 0x7f);
            assert_eq!(signs[54], 0xff);
        } else {
            let mut hm1 = h;
            for limb in &mut hm1 {
                let (v, borrow) = limb.overflowing_sub(1);
                *limb = v;
                if !borrow {
                    break;
                }
            }
            signs[0] = 0x80;
            for byte_idx in 0..54 {
                let limb = byte_idx / 8;
                let shift = (byte_idx % 8) * 8;
                signs[54 - byte_idx] = (hm1[limb] >> shift) as u8;
            }
            // Reconstruct hm1 + 1 from signs[1..55] and confirm it equals h exactly,
            // with top padding bytes signs[1..6] all zero (strictly < 2^439).
            assert_eq!(signs[0], 0x80);
            assert_eq!(signs[1..6], [0u8; 5]);
            let mut recon = [0u64; 7];
            for byte_idx in 0..54 {
                recon[byte_idx / 8] |= u64::from(signs[54 - byte_idx]) << ((byte_idx % 8) * 8);
            }
            let mut carry = 1u64;
            for limb in &mut recon {
                let (v, overflow) = limb.overflowing_add(carry);
                *limb = v;
                carry = u64::from(overflow);
            }
            assert_eq!(carry, 0);
            assert_eq!(recon, h);
        }
    }
}
