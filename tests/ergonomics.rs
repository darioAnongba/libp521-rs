use secp521r1::{SecretKey, Signature};

#[test]
fn no_std_signature_display_fromstr_and_tryfrom() {
    let mut sk_raw = [0u8; 66];
    sk_raw[0] = 0x10;
    sk_raw[65] = 1;
    let sk = SecretKey::try_from(sk_raw).unwrap();
    assert_eq!(
        *SecretKey::try_from(sk_raw.as_slice()).unwrap().to_bytes(),
        *sk.to_bytes()
    );

    let mut raw = [0u8; 131];
    raw[0] = 0x18;
    raw[130] = 1;
    let sig = Signature::try_from(raw).unwrap();
    let hex_str = sig.to_string();
    assert_eq!(hex_str.len(), 262);
    assert_eq!(hex_str.parse::<Signature>().unwrap(), sig);
    assert_eq!(Signature::try_from(raw.as_slice()).unwrap(), sig);
    let back: [u8; 131] = sig.into();
    assert_eq!(back, raw);
}

#[cfg(feature = "std")]
#[test]
fn display_fromstr_ord_hash_and_tryfrom() {
    use secp521r1::PublicKey;
    use std::collections::{BTreeSet, HashSet};

    let mut raw1 = [0u8; 66];
    raw1[65] = 1;
    let mut raw2 = [0u8; 66];
    raw2[65] = 2;

    let sk1 = SecretKey::from_scalar_bytes(&raw1).unwrap();
    let sk2 = SecretKey::from_scalar_bytes(&raw2).unwrap();
    let typed1: [u8; 66] = *sk1.to_bytes();
    assert_eq!(*SecretKey::try_from(typed1).unwrap().to_bytes(), typed1);
    assert_eq!(
        *SecretKey::try_from(typed1.as_slice()).unwrap().to_bytes(),
        typed1
    );

    let pk1 = sk1.public_key();
    let pk2 = sk2.public_key();
    let pk1_hex = pk1.to_string();
    assert_eq!(pk1_hex.len(), 132);
    assert_eq!(pk1_hex.parse::<PublicKey>().unwrap(), pk1);
    assert_eq!(pk1_hex.to_uppercase().parse::<PublicKey>().unwrap(), pk1);
    assert!("not-hex".parse::<PublicKey>().is_err());

    let pk1_arr: [u8; 66] = pk1.into();
    assert_eq!(PublicKey::try_from(pk1_arr.as_slice()).unwrap(), pk1);

    // Ord & Hash consistency with canonical wire bytes.
    assert_eq!(pk1.cmp(&pk2), pk1.to_bytes().cmp(&pk2.to_bytes()));
    let mut btree = BTreeSet::new();
    btree.insert(pk1);
    btree.insert(pk2);
    btree.insert(pk1);
    assert_eq!(btree.len(), 2);
    let mut hset = HashSet::new();
    hset.insert(pk1);
    hset.insert(pk2);
    assert_eq!(hset.len(), 2);

    // Signature Display / FromStr / Ord / Hash / TryFrom.
    let sig1 = sk1.sign_with_aux(b"msg1", &[1; 32]).unwrap();
    let sig2 = sk2.sign_with_aux(b"msg2", &[2; 32]).unwrap();
    let sig1_hex = sig1.to_string();
    assert_eq!(sig1_hex.len(), 262);
    assert_eq!(sig1_hex.parse::<Signature>().unwrap(), sig1);
    assert_eq!(sig1_hex.to_uppercase().parse::<Signature>().unwrap(), sig1);
    assert!("zz".parse::<Signature>().is_err());

    let sig1_arr: [u8; 131] = sig1.into();
    assert_eq!(Signature::try_from(sig1_arr).unwrap(), sig1);
    assert_eq!(Signature::try_from(sig1_arr.as_slice()).unwrap(), sig1);
    assert_eq!(sig1.cmp(&sig2), sig1.as_bytes().cmp(sig2.as_bytes()));
}

#[cfg(all(feature = "std", feature = "serde"))]
#[test]
fn serde_json_roundtrip_and_rejection() {
    use secp521r1::PublicKey;
    let mut raw = [0u8; 66];
    raw[65] = 42;
    let sk = SecretKey::from_scalar_bytes(&raw).unwrap();
    let pk = sk.public_key();
    let sig = sk.sign_with_aux(b"serde-msg", &[7; 32]).unwrap();

    let pk_json = serde_json::to_string(&pk).unwrap();
    assert_eq!(pk_json, format!("\"{pk}\""));
    let pk_back: PublicKey = serde_json::from_str(&pk_json).unwrap();
    assert_eq!(pk_back, pk);

    let sig_json = serde_json::to_string(&sig).unwrap();
    assert_eq!(sig_json, format!("\"{sig}\""));
    let sig_back: Signature = serde_json::from_str(&sig_json).unwrap();
    assert_eq!(sig_back, sig);
    pk_back.verify(b"serde-msg", &sig_back).unwrap();

    // Invalid hex or bad header rejected on deserialization.
    assert!(serde_json::from_str::<PublicKey>("\"0000\"").is_err());
    assert!(serde_json::from_str::<Signature>("\"0000\"").is_err());
}

#[cfg(feature = "rand-core")]
#[test]
fn rand_core_keygen_and_sign_no_std_and_std() {
    use rand_core::{CryptoRng, Error as RngError, RngCore};
    use secp521r1::{BASE_WORDS, BaseContext, EXTEND_WORDS, Work};

    struct TestRng(u64);
    impl RngCore for TestRng {
        fn next_u32(&mut self) -> u32 {
            self.next_u64() as u32
        }
        fn next_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn fill_bytes(&mut self, dest: &mut [u8]) {
            for chunk in dest.chunks_mut(8) {
                let bytes = self.next_u64().to_le_bytes();
                chunk.copy_from_slice(&bytes[..chunk.len()]);
            }
        }
        fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), RngError> {
            self.fill_bytes(dest);
            Ok(())
        }
    }
    impl CryptoRng for TestRng {}

    let mut rng = TestRng(0xdead_beef_cafe_babe);
    let sk = SecretKey::generate_with_rng(&mut rng).unwrap();

    let mut base_words = vec![0u64; BASE_WORDS];
    let mut extend_words = vec![0u64; EXTEND_WORDS];
    let mut work = Box::new(Work::new());
    let base = BaseContext::new(&mut base_words, &mut work).unwrap();
    let ctx = base.extend(&mut extend_words, &mut work).unwrap();

    let pk = ctx.public_key(&mut work, &sk);
    let sig = ctx
        .sign_with_rng(&mut work, &sk, b"rng-no-std", &mut rng)
        .unwrap();
    ctx.verify(&mut work, &pk, b"rng-no-std", &sig).unwrap();

    #[cfg(feature = "std")]
    {
        let sig_std = sk.sign_with_rng(b"rng-std", &mut rng).unwrap();
        pk.verify(b"rng-std", &sig_std).unwrap();
    }
}
