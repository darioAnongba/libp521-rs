#![cfg(all(feature = "std", feature = "experimental"))]

use secp521r1::{
    PublicKey, SecretKey,
    adaptor::{AdaptorSecret, PreSignature},
    hd::{Extended, HARDENED, Node, identifier},
    musig2::{Reservation, Roster},
};
use std::collections::BTreeMap;

fn parse_kv(text: &str) -> BTreeMap<String, Vec<u8>> {
    let mut map = BTreeMap::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let (k, v) = line.split_once(' ').expect("key value line");
        map.insert(k.to_string(), hex::decode(v).expect("hex value"));
    }
    map
}

fn small_key(v: u8) -> SecretKey {
    let mut b = [0u8; 66];
    b[65] = v;
    SecretKey::from_scalar_bytes(&b).unwrap()
}

#[test]
fn go_adaptor_vectors() {
    let expected = parse_kv(include_str!("vectors/experimental/adaptor.txt"));
    let sk = small_key(3);
    let pk = sk.public_key();
    assert_eq!(pk.to_bytes().as_slice(), expected["public"].as_slice());

    let msg = b"libp521";
    let mut aux = [0u8; 32];
    aux[31] = 4;

    for (prefix, secret_val) in [("even", 9u8), ("odd", 7u8)] {
        let mut s_bytes = [0u8; 66];
        s_bytes[65] = secret_val;
        assert_eq!(
            s_bytes.as_slice(),
            expected[&format!("{prefix}.secret")].as_slice()
        );
        let secret = AdaptorSecret::from_scalar_bytes(&s_bytes).unwrap();
        let adaptor = secret.point();
        assert_eq!(
            adaptor.to_bytes().as_slice(),
            expected[&format!("{prefix}.adaptor")].as_slice()
        );

        let pre = sk.pre_sign(msg, adaptor, &aux).unwrap();
        assert_eq!(
            pre.to_bytes().as_slice(),
            expected[&format!("{prefix}.presignature")].as_slice(),
            "{prefix} pre-signature mismatch"
        );
        assert_eq!(PreSignature::from_bytes(&pre.to_bytes()).unwrap(), pre);
        pre.verify(pk, msg, adaptor).unwrap();

        let completed = pre.adapt(pk, msg, adaptor, &secret).unwrap();
        assert_eq!(
            completed.to_bytes().as_slice(),
            expected[&format!("{prefix}.signature")].as_slice(),
            "{prefix} completed signature mismatch"
        );
        pk.verify(msg, &completed).unwrap();
        pk.prepare_verifier().verify(msg, &completed).unwrap();

        let extracted = pre.extract(pk, msg, adaptor, &completed).unwrap();
        assert_eq!(&*extracted.to_scalar_bytes(), &s_bytes);
    }
}

#[test]
fn go_musig2_session_vectors() {
    let cases = [
        (8u8, include_str!("vectors/experimental/session.txt")),
        (10u8, include_str!("vectors/experimental/preprocess.txt")),
        (12u8, include_str!("vectors/experimental/tweaked.txt")),
    ];

    let num32 = |n: u8| {
        let mut b = [0u8; 32];
        b[31] = n;
        b
    };

    for (first, expected_str) in cases {
        let keys = [small_key(3), small_key(5)];
        let pubs = [keys[0].public_key(), keys[1].public_key()];
        let roster = Roster::new(&pubs).unwrap();
        let roster = if first == 12 {
            // Confirm prepared verifier does not leak across tweaks.
            let _ = roster.prepare_verifier();
            let mut t1 = [0u8; 66];
            t1[65] = 7;
            let mut t2 = [0u8; 66];
            t2[65] = 11;
            roster.with_tweaks(&[t1, t2]).unwrap()
        } else {
            roster
        };
        if first == 10 {
            let _ = roster.prepare_verifier();
        }

        let msg = num32(1);
        let s0 = match first {
            12 => Reservation::new_with_entropy(&keys[0], &num32(first))
                .unwrap()
                .claim(&roster)
                .unwrap()
                .bind(msg),
            10 => roster
                .preprocess_with_entropy(&keys[0], &num32(first))
                .unwrap()
                .bind(msg),
            _ => roster
                .start_with_entropy(&keys[0], msg, &num32(first))
                .unwrap(),
        };
        let s1 = match first {
            10 => roster
                .preprocess_with_entropy(&keys[1], &num32(first + 1))
                .unwrap()
                .bind(msg),
            _ => roster
                .start_with_entropy(&keys[1], msg, &num32(first + 1))
                .unwrap(),
        };

        let pairs = [s0.public_nonce(), s1.public_nonce()];
        let share0 = s0.sign(&pairs).unwrap();
        let share1 = s1.sign(&pairs).unwrap();
        let shares = [share0, share1];

        roster.verify_share(&msg, &pairs, 0, &share0).unwrap();
        roster.verify_share(&msg, &pairs, 1, &share1).unwrap();

        let sig = roster.combine(&msg, &pairs, &shares).unwrap();
        roster.public_key().verify(&msg, &sig).unwrap();
        roster.prepare_verifier().verify(&msg, &sig).unwrap();

        let mut actual = String::new();
        for (name, data) in [
            ("aggregate", roster.public_key().to_bytes().as_slice()),
            ("nonceA", pairs[0].as_slice()),
            ("nonceB", pairs[1].as_slice()),
            ("shareA", shares[0].as_slice()),
            ("shareB", shares[1].as_slice()),
            ("combined", sig.as_bytes().as_slice()),
        ] {
            actual.push_str(&format!("{name} {}\n", hex::encode(data)));
        }
        assert_eq!(
            actual, expected_str,
            "musig2 fixture mismatch for case {first}"
        );
    }
}

#[test]
fn go_hd_vectors() {
    let signing_kv = parse_kv(include_str!("vectors/experimental/signing.txt"));
    let seed: [u8; 64] = core::array::from_fn(|i| i as u8);

    let root = Node::<SecretKey>::master(&seed).unwrap();
    let hard = root.child(HARDENED + 7).unwrap();
    let normal = hard.child(42).unwrap();
    let grandchild = normal.child(17).unwrap();

    for (label, node) in [("master", &root), ("hardened", &hard), ("normal", &normal)] {
        let mut combined = Vec::with_capacity(130);
        combined.extend_from_slice(&*node.extended().key.to_scalar_bytes());
        combined.extend_from_slice(&node.extended().chain);
        assert_eq!(
            combined, signing_kv[label],
            "signing.txt HD {label} mismatch"
        );
    }

    // Watch-only public derivation matches private normal derivation.
    let neutered = hard.neuter();
    assert!(neutered.child(HARDENED).is_err());
    let pub_normal = neutered.child(42).unwrap();
    assert_eq!(
        pub_normal.extended().key,
        normal.extended().key.public_key()
    );
    assert_eq!(pub_normal.extended().chain, normal.extended().chain);
    let pub_grandchild = pub_normal.child(17).unwrap();
    assert_eq!(
        pub_grandchild.extended().key,
        grandchild.extended().key.public_key()
    );

    // Check all 146-byte envelopes and 32-byte IDs against hd.txt.
    let hd_lines: Vec<(&str, Vec<u8>)> = include_str!("vectors/experimental/hd.txt")
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| {
            let (k, v) = l.split_once(' ').unwrap();
            (k, hex::decode(v).unwrap())
        })
        .collect();

    // hd.txt has 4 nodes in order: master (0..6), hardened (6..12), normal 42 (12..18), normal 17 (18..24).
    let nodes = [&root, &hard, &normal, &grandchild];
    for (idx, node) in nodes.iter().enumerate() {
        let base = idx * 6;
        let expected_id = &hd_lines[base + 3].1;
        let expected_priv = &hd_lines[base + 4].1;
        let expected_pub = &hd_lines[base + 5].1;

        assert_eq!(
            identifier(node.extended().key.public_key()).as_slice(),
            expected_id.as_slice(),
            "hd.txt id mismatch at depth {idx}"
        );
        assert_eq!(
            node.to_private().as_ref(),
            expected_priv.as_slice(),
            "hd.txt private envelope mismatch at depth {idx}"
        );
        assert_eq!(
            node.neuter().to_public().as_slice(),
            expected_pub.as_slice(),
            "hd.txt public envelope mismatch at depth {idx}"
        );

        // Round-trip private and public envelopes.
        let dec_priv = Node::<SecretKey>::from_private(&node.to_private()).unwrap();
        assert_eq!(&*dec_priv.to_private(), &*node.to_private());
        let dec_pub = Node::<PublicKey>::from_public(&node.neuter().to_public()).unwrap();
        assert_eq!(dec_pub.to_public(), node.neuter().to_public());
        assert!(Node::<PublicKey>::from_public(&node.to_private()).is_err());
        assert!(Node::<SecretKey>::from_private(&node.neuter().to_public()).is_err());
    }

    // Also verify Extended standalone API matches Node.
    let ext = Extended::<SecretKey>::master(&seed)
        .unwrap()
        .child(HARDENED + 7)
        .unwrap()
        .child(42)
        .unwrap();
    assert_eq!(
        &*ext.key.to_scalar_bytes(),
        &*normal.extended().key.to_scalar_bytes()
    );
    assert_eq!(ext.chain, normal.extended().chain);

    // Also verify signing.txt xSHA256 & optional cSHAKE128 signatures match Go!
    let k3 = small_key(3);
    let mut aux = [0u8; 32];
    aux[31] = 4;
    let sig = k3.sign_with_aux(b"libp521", &aux).unwrap();
    assert_eq!(
        sig.as_bytes().as_slice(),
        signing_kv["signature"].as_slice()
    );

    #[cfg(feature = "cshake")]
    {
        let alt = k3
            .sign_with_xof(b"libp521", &aux, secp521r1::NonceXof::CShake128)
            .unwrap();
        assert_eq!(
            alt.as_bytes().as_slice(),
            signing_kv["alternative.signature"].as_slice()
        );
    }
}
