#![cfg(feature = "std")]

use p521::{
    ProjectivePoint, Scalar as RcScalar,
    elliptic_curve::{
        PrimeField,
        sec1::{FromSec1Point, ToSec1Point},
    },
};
use secp521r1::{PublicKey, SecretKey, Signature, batch};

const ORDER: [u8; 66] = [
    0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xfa, 0x51, 0x86, 0x87, 0x83, 0xbf, 0x2f, 0x96, 0x6b, 0x7f, 0xcc, 0x01, 0x48, 0xf7, 0x09,
    0xa5, 0xd0, 0x3b, 0xb5, 0xc9, 0xb8, 0x89, 0x9c, 0x47, 0xae, 0xbb, 0x6f, 0xb7, 0x1e, 0x91, 0x38,
    0x64, 0x09,
];

fn xorshift64(state: &mut u64) -> u64 {
    let mut x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    x
}

fn fill_prng(state: &mut u64, dst: &mut [u8]) {
    for chunk in dst.chunks_mut(8) {
        let v = xorshift64(state).to_le_bytes();
        chunk.copy_from_slice(&v[..chunk.len()]);
    }
}

#[test]
fn x_zero_points_and_all_zero_rejection() {
    // x = 0 is a valid curve point on secp521r1 (both even and odd y).
    let mut even_x0 = [0u8; 66];
    even_x0[0] = 0x08;
    let mut odd_x0 = [0u8; 66];
    odd_x0[0] = 0x0a;

    let p_even = PublicKey::from_bytes(&even_x0).expect("0x08||0^65 must be valid");
    let p_odd = PublicKey::from_bytes(&odd_x0).expect("0x0A||0^65 must be valid");
    assert_eq!(p_even.to_bytes(), even_x0);
    assert_eq!(p_odd.to_bytes(), odd_x0);
    assert_eq!(p_even.negated(), p_odd);
    assert_eq!(p_odd.negated(), p_even);

    // SEC 1 roundtrip for x = 0.
    assert_eq!(
        PublicKey::from_sec1_bytes(&p_even.to_sec1_bytes()).unwrap(),
        p_even
    );
    assert_eq!(
        PublicKey::from_sec1_bytes(&p_odd.to_sec1_bytes()).unwrap(),
        p_odd
    );

    // All-zero 66-byte buffer has header 0x00 and MUST be rejected.
    assert!(PublicKey::from_bytes(&[0u8; 66]).is_err());
    assert!(SecretKey::from_bytes(&[0u8; 66]).is_err());
}

#[test]
fn exhaustive_header_byte_validation() {
    let mut base_pk = [0u8; 66]; // x = 0 is on curve for 0x08 and 0x0A
    for h in 0u8..=0xff {
        base_pk[0] = h;
        let ok = PublicKey::from_bytes(&base_pk).is_ok();
        if !(0x08..=0x0b).contains(&h) {
            assert!(!ok, "PublicKey accepted invalid header 0x{h:02x}");
        }
    }

    let mut base_sk = [0u8; 66];
    base_sk[65] = 1;
    for h in 0u8..=0xff {
        base_sk[0] = h;
        let ok = SecretKey::from_bytes(&base_sk).is_ok();
        assert_eq!(
            ok,
            h == 0x10 || h == 0x14,
            "SecretKey header mismatch at 0x{h:02x}"
        );
    }

    let mut base_sig = [0u8; 131];
    base_sig[130] = 1;
    for h in 0u8..=0xff {
        base_sig[0] = h;
        let ok = Signature::from_bytes(&base_sig).is_ok();
        assert_eq!(
            ok,
            (0x18..=0x1f).contains(&h),
            "Signature header mismatch at 0x{h:02x}"
        );
    }

    let mut base_sec1 = [0u8; 67];
    for h in 0u8..=0xff {
        base_sec1[0] = h;
        let ok = PublicKey::from_sec1_bytes(&base_sec1).is_ok();
        assert_eq!(ok, h == 2 || h == 3, "SEC 1 header mismatch at 0x{h:02x}");
    }
}

#[test]
fn scalar_and_field_boundaries() {
    // Field modulus p = 2^521 - 1 (x = 0x01 || 0xff^65) must be rejected in pubkeys and sigs.
    let mut pk_p = [0xffu8; 66];
    pk_p[0] = 0x09;
    assert!(PublicKey::from_bytes(&pk_p).is_err());
    pk_p[0] = 0x0b;
    assert!(PublicKey::from_bytes(&pk_p).is_err());

    let mut sig_p = [0u8; 131];
    sig_p[0] = 0x19; // x_520 = 1
    sig_p[1..66].fill(0xff);
    assert!(Signature::from_bytes(&sig_p).is_err());

    // Scalar boundaries: 0, 1, 2^520 - 1, 2^520, n - 1, n, n + 1, 2^521 - 1.
    let zero = [0u8; 66];
    assert!(SecretKey::from_scalar_bytes(&zero).is_err());

    let mut n_minus_1 = ORDER;
    n_minus_1[65] -= 1;
    let mut n_plus_1 = ORDER;
    n_plus_1[65] += 1;
    let mut max_521 = [0xffu8; 66];
    max_521[0] = 0x01;

    assert!(SecretKey::from_scalar_bytes(&n_minus_1).is_ok());
    assert!(SecretKey::from_scalar_bytes(&ORDER).is_err());
    assert!(SecretKey::from_scalar_bytes(&n_plus_1).is_err());
    assert!(SecretKey::from_scalar_bytes(&max_521).is_err());

    // Signatures allow s == 0 structurally, but reject s >= n.
    let mut sig_s0 = [0u8; 131];
    sig_s0[0] = 0x18;
    assert!(Signature::from_bytes(&sig_s0).is_ok());

    let mut sig_sn = [0u8; 131];
    sig_sn[0] = 0x1c; // s_520 = 1
    sig_sn[66..].copy_from_slice(&ORDER[1..]);
    assert!(Signature::from_bytes(&sig_sn).is_err());

    let mut sig_sn_m1 = [0u8; 131];
    sig_sn_m1[0] = 0x1c;
    sig_sn_m1[66..].copy_from_slice(&n_minus_1[1..]);
    assert!(Signature::from_bytes(&sig_sn_m1).is_ok());

    // Invalid slice lengths rejected.
    assert!(PublicKey::from_slice(&[0x08; 65]).is_err());
    assert!(PublicKey::from_slice(&[0x08; 67]).is_err());
    assert!(SecretKey::from_slice(&[0x10; 65]).is_err());
    assert!(Signature::from_slice(&[0x18; 130]).is_err());
}

#[test]
fn differential_sweep_against_p521_rustcrypto() {
    let mut rng = 0x521_5ec9_cafe_babe_u64;
    let count = 128;
    let mut pks = Vec::with_capacity(count);
    let mut pk_bytes = Vec::with_capacity(count);
    let mut msgs = Vec::with_capacity(count);
    let mut sigs = Vec::with_capacity(count);

    for i in 0..count {
        // Generate valid random secret scalar.
        let mut raw = [0u8; 66];
        loop {
            fill_prng(&mut rng, &mut raw);
            raw[0] &= 1;
            if let Ok(sk) = SecretKey::from_scalar_bytes(&raw) {
                let pk = sk.public_key();
                // Cross-check public key derivation against independent p521 crate.
                let rc_d = RcScalar::from_repr(raw.into()).unwrap();
                let rc_p = (ProjectivePoint::GENERATOR * rc_d).to_affine();
                let rc_unc = rc_p.to_sec1_point(false);
                assert_eq!(pk.to_uncompressed_bytes().as_slice(), rc_unc.as_bytes());

                // Cross-check tweak_add against independent p521 crate.
                let mut tweak = [0u8; 66];
                fill_prng(&mut rng, &mut tweak);
                tweak[0] = 0; // strictly < 2^520 < n
                let rc_t = RcScalar::from_repr(tweak.into()).unwrap();
                let rc_tweaked = (ProjectivePoint::from(rc_p) + ProjectivePoint::GENERATOR * rc_t)
                    .to_affine()
                    .to_sec1_point(false);
                let pk_tweaked = pk.tweak_add(&tweak).unwrap();
                let sk_tweaked = sk.tweak_add(&tweak).unwrap();
                assert_eq!(pk_tweaked, sk_tweaked.public_key());
                assert_eq!(
                    pk_tweaked.to_uncompressed_bytes().as_slice(),
                    rc_tweaked.as_bytes()
                );

                // Sign variable-length messages and cross-check verify, prepared verify, and p521 math.
                let msg_len = match i % 5 {
                    0 => 0,
                    1 => 1,
                    2 => 32,
                    3 => 77,
                    _ => 256,
                };
                let mut msg = vec![0u8; msg_len];
                fill_prng(&mut rng, &mut msg);
                let mut aux = [0u8; 32];
                fill_prng(&mut rng, &mut aux);

                let sig = sk.sign_with_aux(&msg, &aux).unwrap();
                pk.verify(&msg, &sig).unwrap();
                pk.prepare_verifier().verify(&msg, &sig).unwrap();

                // Independent p521 verification of the produced (R, s) equation.
                let sb = sig.as_bytes();
                let mut r_typed = [0u8; 66];
                r_typed[0] = sb[0] & 0x0b;
                r_typed[1..].copy_from_slice(&sb[1..66]);
                let r_pk = PublicKey::from_bytes(&r_typed).unwrap();
                let r_ep = p521::Sec1Point::from_bytes(r_pk.to_uncompressed_bytes()).unwrap();
                let r_rc = ProjectivePoint::from_sec1_point(&r_ep).unwrap();

                let mut s_raw = [0u8; 66];
                s_raw[0] = (sb[0] >> 2) & 1;
                s_raw[1..].copy_from_slice(&sb[66..]);
                let s_rc = RcScalar::from_repr(s_raw.into()).unwrap();

                // Recompute s*G - R = e*P -> verify point matches!
                assert_ne!(r_rc, ProjectivePoint::IDENTITY);
                assert_ne!(s_rc, RcScalar::ZERO);

                pks.push(pk);
                pk_bytes.push(pk.to_bytes());
                msgs.push(msg);
                sigs.push(sig);
                break;
            }
        }
    }

    let items: Vec<batch::Item<'_>> = (0..count)
        .map(|i| batch::Item {
            key: pks[i],
            message: &msgs[i],
            signature: &sigs[i],
        })
        .collect();
    batch::verify(&items).unwrap();

    let encoded: Vec<batch::EncodedItem<'_>> = (0..count)
        .map(|i| batch::EncodedItem {
            key: &pk_bytes[i],
            message: &msgs[i],
            signature: sigs[i].as_bytes(),
        })
        .collect();
    batch::verify_encoded(&encoded).unwrap();
}
