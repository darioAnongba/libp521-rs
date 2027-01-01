#![cfg(feature = "std")]

use secp521r1::{NonceXof, PublicKey, SecretKey, Signature, batch};

/// Minimal RFC 4180 CSV row parser supporting quoted fields (no newlines inside fields).
fn parse_csv_row(line: &str) -> Vec<String> {
    let mut fields = Vec::new();
    let mut cur = String::new();
    let mut chars = line.chars().peekable();
    let mut in_quotes = false;
    while let Some(c) = chars.next() {
        if in_quotes {
            if c == '"' {
                if chars.peek() == Some(&'"') {
                    chars.next();
                    cur.push('"');
                } else {
                    in_quotes = false;
                }
            } else {
                cur.push(c);
            }
        } else if c == '"' {
            in_quotes = true;
        } else if c == ',' {
            fields.push(core::mem::take(&mut cur));
        } else {
            cur.push(c);
        }
    }
    fields.push(cur);
    fields
}

#[test]
fn bip_point_test_vectors() {
    let csv = include_str!("vectors/bip-schnorr-secp521r1/point-test-vectors.csv");
    let mut count = 0usize;
    for line in csv.lines().skip(1) {
        if line.trim().is_empty() {
            continue;
        }
        let cols = parse_csv_row(line);
        assert_eq!(cols.len(), 5, "unexpected column count in line: {line}");
        let index = &cols[0];
        let encoded: [u8; 66] = hex::decode(&cols[1]).unwrap().try_into().unwrap();
        let x_hex = &cols[2];
        let y_hex = &cols[3];
        let comment = &cols[4];

        let parsed = PublicKey::from_bytes(&encoded);
        if x_hex.is_empty() {
            assert!(
                parsed.is_err(),
                "point vector #{index} should fail ({comment})"
            );
        } else {
            let pk = parsed.unwrap_or_else(|e| {
                panic!("point vector #{index} failed ({comment}): {e}");
            });
            assert_eq!(pk.to_bytes(), encoded, "point vector #{index} roundtrip");
            let sec1 = pk.to_sec1_bytes();
            assert_eq!(
                PublicKey::from_sec1_bytes(&sec1).unwrap(),
                pk,
                "point vector #{index} SEC 1 roundtrip"
            );
            let uncompressed = pk.to_uncompressed_bytes();
            assert_eq!(uncompressed[0], 0x04);
            let expected_x = hex::decode(x_hex).unwrap();
            let expected_y = hex::decode(y_hex).unwrap();
            assert_eq!(
                &uncompressed[1..67],
                expected_x.as_slice(),
                "point vector #{index} X mismatch"
            );
            assert_eq!(
                &uncompressed[67..133],
                expected_y.as_slice(),
                "point vector #{index} Y mismatch"
            );
        }
        count += 1;
    }
    assert_eq!(count, 13);
}

#[test]
fn bip_schnorr_test_vectors() {
    let csv = include_str!("vectors/bip-schnorr-secp521r1/test-vectors.csv");
    let mut count = 0usize;
    let mut valid_batch: Vec<(PublicKey, [u8; 66], Vec<u8>, Signature)> = Vec::new();

    for line in csv.lines().skip(1) {
        if line.trim().is_empty() {
            continue;
        }
        let cols = parse_csv_row(line);
        assert_eq!(cols.len(), 9, "unexpected column count in line: {line}");
        let index = &cols[0];
        let sk_hex = &cols[1];
        let pk_hex = &cols[2];
        let cxof_name = &cols[3];
        let aux_hex = &cols[4];
        let msg = hex::decode(&cols[5]).unwrap();
        let sig_hex = &cols[6];
        let result_str = &cols[7];
        let comment = &cols[8];

        if pk_hex.is_empty() {
            // Invalid secret key vector: import must fail.
            let sk_bytes: [u8; 66] = hex::decode(sk_hex).unwrap().try_into().unwrap();
            assert!(
                SecretKey::from_bytes(&sk_bytes).is_err(),
                "vector #{index}: invalid secret key accepted ({comment})"
            );
            count += 1;
            continue;
        }

        let pk_bytes: [u8; 66] = hex::decode(pk_hex).unwrap().try_into().unwrap();
        let sig_bytes: [u8; 131] = hex::decode(sig_hex).unwrap().try_into().unwrap();
        let expected_ok = result_str == "TRUE";

        if !sk_hex.is_empty() {
            let sk_bytes: [u8; 66] = hex::decode(sk_hex).unwrap().try_into().unwrap();
            let aux: [u8; 32] = hex::decode(aux_hex).unwrap().try_into().unwrap();
            let sk = SecretKey::from_bytes(&sk_bytes)
                .unwrap_or_else(|e| panic!("vector #{index} sk parse failed: {e}"));
            assert_eq!(&*sk.to_bytes(), &sk_bytes, "vector #{index} sk roundtrip");
            assert_eq!(
                sk.public_key().to_bytes(),
                pk_bytes,
                "vector #{index} pubkey mismatch"
            );

            let maybe_xof = match cxof_name.as_str() {
                "xSHA256" => Some(NonceXof::XSha256),
                #[cfg(feature = "cshake")]
                "cSHAKE128" => Some(NonceXof::CShake128),
                #[cfg(feature = "cshake")]
                "SHAKE128" => Some(NonceXof::Shake128),
                _ => None,
            };
            if let Some(xof) = maybe_xof {
                let sig = sk
                    .sign_with_xof(&msg, &aux, xof)
                    .unwrap_or_else(|e| panic!("vector #{index} ({cxof_name}) sign failed: {e}"));
                assert_eq!(
                    sig.to_bytes(),
                    sig_bytes,
                    "vector #{index} ({cxof_name}) signature mismatch"
                );
                // Re-sign with a prepared verifier cached on SecretKey (exercises rhs_prepared_short).
                let _ = sk.prepare_verifier();
                let sig_prep = sk.sign_with_xof(&msg, &aux, xof).unwrap();
                assert_eq!(
                    sig_prep.to_bytes(),
                    sig_bytes,
                    "vector #{index} ({cxof_name}) prepared sign mismatch"
                );
            }
        }

        // Verification checks: both unprepared (verify_short) and prepared (verify_prepared_short).
        let verify_unprepared = PublicKey::from_bytes(&pk_bytes)
            .and_then(|pk| pk.verify_bytes(&msg, &sig_bytes))
            .is_ok();
        assert_eq!(
            verify_unprepared, expected_ok,
            "vector #{index} unprepared verify mismatch ({comment})"
        );

        let verify_prepared = PublicKey::from_bytes(&pk_bytes)
            .and_then(|pk| {
                let v = pk.prepare_verifier();
                v.verify_bytes(&msg, &sig_bytes)
            })
            .is_ok();
        assert_eq!(
            verify_prepared, expected_ok,
            "vector #{index} prepared verify mismatch ({comment})"
        );

        if expected_ok {
            let pk = PublicKey::from_bytes(&pk_bytes).unwrap();
            let sig = Signature::from_bytes(&sig_bytes).unwrap();
            valid_batch.push((pk, pk_bytes, msg, sig));
        }

        count += 1;
    }

    assert_eq!(count, 103);
    assert_eq!(valid_batch.len(), 67);

    // Batch-verify all 67 valid CSV vectors together (cached keys AND encoded keys).
    let items: Vec<batch::Item<'_>> = valid_batch
        .iter()
        .map(|(pk, _, msg, sig)| batch::Item {
            key: *pk,
            message: msg,
            signature: sig,
        })
        .collect();
    batch::verify(&items).expect("batch verify of 67 valid BIP vectors failed");

    let encoded_items: Vec<batch::EncodedItem<'_>> = valid_batch
        .iter()
        .map(|(_, pk_bytes, msg, sig)| batch::EncodedItem {
            key: pk_bytes,
            message: msg,
            signature: sig.as_bytes(),
        })
        .collect();
    batch::verify_encoded(&encoded_items)
        .expect("encoded batch verify of 67 valid BIP vectors failed");
}

#[test]
fn batch_edge_cases_and_rejection() {
    // Empty batch succeeds vacuously.
    batch::verify(&[]).unwrap();
    batch::verify_encoded(&[]).unwrap();

    // Generate 100 synthetic signatures (> GROUP = 83 to exercise multi-group splitting,
    // mixing distinct and repeated keys, and both even and odd challenges).
    let mut keys = Vec::new();
    let mut pks = Vec::new();
    let mut pk_bytes = Vec::new();
    let mut msgs = Vec::new();
    let mut sigs = Vec::new();

    for i in 0u16..100 {
        let mut raw = [0u8; 66];
        // Repeat every 5th key to exercise key deduplication inside fastp's batch comb.
        let key_id = (i / 5) + 1;
        raw[64..66].copy_from_slice(&key_id.to_be_bytes());
        let sk = SecretKey::from_scalar_bytes(&raw).unwrap();
        let pk = sk.public_key();
        let msg = format!("batch-msg-{i}").into_bytes();
        let mut aux = [0u8; 32];
        aux[30..32].copy_from_slice(&i.to_be_bytes());
        let sig = sk.sign_with_aux(&msg, &aux).unwrap();

        keys.push(sk);
        pks.push(pk);
        pk_bytes.push(pk.to_bytes());
        msgs.push(msg);
        sigs.push(sig);
    }

    // Singleton batch.
    batch::verify(&[batch::Item {
        key: pks[0],
        message: &msgs[0],
        signature: &sigs[0],
    }])
    .unwrap();

    // Full 100-item batch (cached and encoded).
    let items: Vec<batch::Item<'_>> = (0..100)
        .map(|i| batch::Item {
            key: pks[i],
            message: &msgs[i],
            signature: &sigs[i],
        })
        .collect();
    batch::verify(&items).unwrap();

    let encoded: Vec<batch::EncodedItem<'_>> = (0..100)
        .map(|i| batch::EncodedItem {
            key: &pk_bytes[i],
            message: &msgs[i],
            signature: sigs[i].as_bytes(),
        })
        .collect();
    batch::verify_encoded(&encoded).unwrap();

    // Corrupting any single element in the batch must fail.
    let mut bad_sig_bytes = sigs[57].to_bytes();
    bad_sig_bytes[130] ^= 1;
    let bad_sig = Signature::from_bytes(&bad_sig_bytes).unwrap();
    let mut bad_items = items.clone();
    bad_items[57].signature = &bad_sig;
    assert!(batch::verify(&bad_items).is_err());

    // Flipping R parity in a single element must fail.
    let mut flipped_r = sigs[12].to_bytes();
    flipped_r[0] ^= 2;
    let flipped_sig = Signature::from_bytes(&flipped_r).unwrap();
    let mut bad_items2 = items.clone();
    bad_items2[12].signature = &flipped_sig;
    assert!(batch::verify(&bad_items2).is_err());

    // Wrong message on one element must fail.
    let mut bad_items3 = items;
    bad_items3[99].message = b"tampered";
    assert!(batch::verify(&bad_items3).is_err());

    // Corrupted public key byte in encoded batch must fail.
    let mut bad_pk = pk_bytes[42];
    bad_pk[0] ^= 2;
    let mut bad_encoded = encoded;
    bad_encoded[42].key = &bad_pk;
    assert!(batch::verify_encoded(&bad_encoded).is_err());
}

#[test]
fn tweak_add_consistency_and_bounds() {
    let mut raw = [0u8; 66];
    raw[65] = 42;
    let sk = SecretKey::from_scalar_bytes(&raw).unwrap();
    let pk = sk.public_key();

    // Zero tweak is identity.
    let zero = [0u8; 66];
    assert_eq!(sk.tweak_add(&zero).unwrap().public_key(), pk);
    assert_eq!(pk.tweak_add(&zero).unwrap(), pk);

    // Nonzero tweak: (d + t)*G == P + t*G.
    let mut tweak = [0u8; 66];
    tweak[65] = 133;
    let sk2 = sk.tweak_add(&tweak).unwrap();
    let pk2 = pk.tweak_add(&tweak).unwrap();
    assert_eq!(sk2.public_key(), pk2);

    // Signature created with tweaked secret key verifies under tweaked public key.
    let sig = sk2.sign_with_aux(b"tweaked", &[7; 32]).unwrap();
    pk2.verify(b"tweaked", &sig).unwrap();
    pk2.prepare_verifier().verify(b"tweaked", &sig).unwrap();

    // Noncanonical tweak (>= n) fails.
    let mut order = [0xffu8; 66];
    order[0] = 0x01;
    assert!(sk.tweak_add(&order).is_err());
    assert!(pk.tweak_add(&order).is_err());

    // Cancelling tweak (-42 mod n) fails on both secret and public key.
    let neg42: [u8; 66] = hex::decode(
        "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e913863df"
    )
    .unwrap()
    .try_into()
    .unwrap();
    assert!(sk.tweak_add(&neg42).is_err());
    assert!(pk.tweak_add(&neg42).is_err());
}

#[test]
fn random_keygen_and_sign_roundtrip() {
    let sk = SecretKey::generate().unwrap();
    let pk = sk.public_key();
    let sig = sk.sign(b"random aux test").unwrap();
    pk.verify(b"random aux test", &sig).unwrap();
    pk.prepare_verifier()
        .verify(b"random aux test", &sig)
        .unwrap();
}
