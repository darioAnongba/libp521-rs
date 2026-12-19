use p521_bitcoin::{
    Error, PublicKey, SigningKey,
    hd::{Extended, HARDENED},
    musig2::Roster,
};

fn vector(name: &str) -> Vec<u8> {
    let (_, hex) = include_str!("vectors/shake256.txt")
        .lines()
        .filter_map(|s| s.split_once(' '))
        .find(|v| v.0 == name)
        .unwrap();
    hex::decode(hex).unwrap()
}
fn key(n: u8) -> SigningKey {
    let mut bytes = [0; 66];
    bytes[65] = n;
    SigningKey::from_bytes(&bytes).unwrap()
}
#[test]
fn odd_y_schnorr() {
    let sk = key(3);
    let pk = sk.public_key();
    assert_eq!(vector("public"), pk.to_bytes());
    assert_eq!(pk.to_bytes()[0] >> 7, 1);
    let mut aux = [0; 32];
    aux[31] = 4;
    let mut sig = sk.sign(b"libp521", &aux).unwrap();
    assert_eq!(vector("signature"), sig);
    assert!(pk.verify(b"", &sig).is_err());
    sig[0] ^= 128;
    assert!(pk.verify(b"libp521", &sig).is_err());
    sig[66] = 2;
    assert_eq!(pk.verify(b"libp521", &sig), Err(Error::Scalar));
}
#[test]
fn exact_hd_path() {
    let seed: [u8; 64] = std::array::from_fn(|i| i as u8);
    let m = Extended::master(&seed).unwrap();
    let h = m.child(HARDENED + 7).unwrap();
    let n = h.child(42).unwrap();
    for (name, node) in [("master", &m), ("hardened", &h), ("normal", &n)] {
        let expected = vector(name);
        assert_eq!(&expected[..66], &*node.key.to_bytes());
        assert_eq!(expected[66..], node.chain);
    }
    let watch = h.neuter().child(42).unwrap();
    assert_eq!(watch.key, n.neuter().key);
    assert_eq!(watch.chain, n.chain);
    assert_eq!(vector("normalPub"), watch.key.to_bytes());
    assert!(matches!(watch.child(HARDENED), Err(Error::Hardened)));
    for len in [31, 65] {
        assert!(matches!(Extended::master(&vec![0; len]), Err(Error::Seed)));
    }
}
#[test]
fn strict_wire() {
    for prefix in 0..=255 {
        let mut bytes = [0; 66];
        bytes[0] = prefix;
        if prefix & 0x7e != 0 {
            assert!(PublicKey::from_bytes(&bytes).is_err());
        }
        if prefix == 0 || prefix == 128 {
            assert_eq!(PublicKey::from_bytes(&bytes).unwrap().to_bytes(), bytes);
        }
    }
    let mut prime = [255; 66];
    prime[0] = 1;
    assert!(PublicKey::from_bytes(&prime).is_err());
    assert!(SigningKey::from_bytes(&prime).is_err());
    assert!(SigningKey::from_bytes(&[0; 66]).is_err());
}
#[test]
fn three_party() {
    let keys = [key(1), key(2), key(3)];
    let pubs = keys.each_ref().map(SigningKey::public_key);
    assert!(Roster::new(&pubs[..1]).is_err());
    assert!(Roster::new(&[pubs[0], pubs[0]]).is_err());
    let r = Roster::new(&pubs).unwrap();
    let msg = [7; 32];
    assert!(r.start(&key(4), msg).is_err());
    let sessions = keys.each_ref().map(|k| r.start(k, msg).unwrap());
    let pairs = sessions.each_ref().map(|s| s.public_nonce());
    let mut shares = sessions.map(|s| s.sign(&pairs).unwrap());
    let sig = r.combine(&msg, &pairs, &shares).unwrap();
    r.public_key().verify(&msg, &sig).unwrap();
    assert!(r.combine(&msg, &[pairs[0]; 3], &shares).is_err());
    assert!(r.combine(&msg, &pairs, &shares[..2]).is_err());
    shares[1][65] ^= 1;
    assert!(r.combine(&msg, &pairs, &shares).is_err());
}

#[test]
fn reject_substituted_nonce_and_infinite_column() {
    let a = key(9);
    let b = key(10);
    let roster = Roster::new(&[a.public_key(), b.public_key()]).unwrap();
    let session = roster.start(&a, [0; 32]).unwrap();
    let own = session.public_nonce();
    let mut opposite = own;
    opposite[0] ^= 128;
    assert!(matches!(session.sign(&[own, opposite]), Err(Error::Point)));
    let next = roster.start(&a, [0; 32]).unwrap();
    assert!(matches!(next.sign(&[own, opposite]), Err(Error::Session)));
}

#[test]
fn normal_derivation_commutes_at_boundaries() {
    let parent = Extended::master(&[1; 32]).unwrap();
    for index in [0, 1, HARDENED - 1] {
        let child = parent.child(index).unwrap().neuter();
        let watch = parent.neuter().child(index).unwrap();
        assert_eq!(child.key, watch.key);
        assert_eq!(child.chain, watch.chain);
    }
}

#[test]
fn ordered_tweaks() {
    let keys = [key(3), key(5)];
    let pubs = keys.each_ref().map(SigningKey::public_key);
    let plain = Roster::new(&pubs).unwrap();
    let create = || Roster::new(&pubs).unwrap();
    assert!(matches!(
        create().with_tweaks(&[[255; 66]]),
        Err(Error::Scalar)
    ));
    let [a, b, total] = [7, 11, 18].map(|n| *key(n).to_bytes());
    let roster = create()
        .with_tweaks(&[[0; 66], a])
        .unwrap()
        .with_tweaks(&[b])
        .unwrap();
    assert_eq!(
        roster.public_key(),
        create().with_tweaks(&[total]).unwrap().public_key()
    );
    let msg = [2; 32];
    let sessions = keys.each_ref().map(|k| roster.start(k, msg).unwrap());
    let pairs = sessions.each_ref().map(|s| s.public_nonce());
    let shares = sessions.map(|s| s.sign(&pairs).unwrap());
    let sig = roster.combine(&msg, &pairs, &shares).unwrap();
    assert!(plain.public_key().verify(&msg, &sig).is_err());
    assert!(plain.combine(&msg, &pairs, &shares).is_err());
}

#[test]
fn mix_early_preprocessed_and_bound_nonces() {
    use p521_bitcoin::musig2::Reservation;

    let [a, b, c] = [key(3), key(5), key(7)];
    let early = Reservation::new(&a).unwrap();
    let first = early.public_nonce();
    let roster = Roster::new(&[a.public_key(), b.public_key(), c.public_key()]).unwrap();
    assert!(Reservation::new(&key(11)).unwrap().claim(&roster).is_err());
    let pending = roster.preprocess(&b).unwrap();
    let second = pending.public_nonce();
    let msg = [42; 32];
    let bound = roster.start(&c, msg).unwrap();
    let pairs = [first, second, bound.public_nonce()];
    let shares = [
        early.claim(&roster).unwrap().bind(msg),
        pending.bind(msg),
        bound,
    ]
    .map(|session| session.sign(&pairs).unwrap());
    assert!(roster.combine(&[0; 32], &pairs, &shares).is_err());
    roster.combine(&msg, &pairs, &shares).unwrap();
}

#[test]
fn batch_includes_musig_signature() {
    use p521_bitcoin::batch::{self, Item};

    let session = include_str!("vectors/session.txt");
    let get = |field| {
        session
            .lines()
            .find_map(|line| {
                let (name, value) = line.split_once(' ')?;
                (name == field).then(|| hex::decode(value).unwrap())
            })
            .unwrap()
    };
    let mut msg = [0; 32];
    msg[31] = 1;
    let mut items = [
        Item {
            key: key(3).public_key(),
            message: b"libp521",
            signature: &vector("signature").try_into().unwrap(),
        },
        Item {
            key: PublicKey::from_bytes(&get("aggregate").try_into().unwrap()).unwrap(),
            message: &msg,
            signature: &get("combined").try_into().unwrap(),
        },
    ];
    assert!(batch::verify(&[]).is_err());
    batch::verify(&items).unwrap();
    for i in 0..items.len() {
        let original = items[i].message;
        items[i].message = b"changed";
        assert_eq!(batch::verify(&items), Err(Error::Verification));
        items[i].message = original;
    }
}

#[test]
fn private_import_strict_at_scalar_boundaries() {
    for row in include_str!("vectors/wire.txt").lines() {
        let fields: Vec<_> = row.split_whitespace().collect();
        let [input, _, _, strict, _] = fields[..] else {
            panic!("bad wire vector");
        };
        let bytes: [u8; 66] = hex::decode(input).unwrap().try_into().unwrap();
        let canonical = strict == "yes";
        match SigningKey::from_bytes(&bytes) {
            Ok(key) => {
                assert!(canonical && bytes != [0; 66]);
                assert_eq!(*key.to_bytes(), bytes);
            }
            Err(e) => {
                assert_eq!(e, Error::Scalar);
                assert!(!canonical || bytes == [0; 66]);
            }
        }
    }
}

#[test]
fn sec1_is_explicit_and_parity_bound() {
    for pk in [
        PublicKey::from_bytes(&[0; 66]).unwrap(),
        key(3).public_key(),
        SigningKey::generate().unwrap().public_key(),
    ] {
        let mut sec = pk.to_compressed();
        assert_eq!(PublicKey::from_compressed(&sec).unwrap(), pk);
        sec[0] ^= 1;
        let flipped = PublicKey::from_compressed(&sec).unwrap();
        let mut packed = pk.to_bytes();
        packed[0] ^= 128;
        assert_eq!(flipped.to_bytes(), packed);
        sec[0] = 4;
        assert_eq!(PublicKey::from_compressed(&sec), Err(Error::Point));
        sec[0] = 2;
        sec[1] = 128;
        assert_eq!(PublicKey::from_compressed(&sec), Err(Error::Point));
    }
}

#[test]
fn packed_sort_and_individual_share_checks() {
    let mut keys = [key(3), key(1), key(5)];
    let pubs = keys.each_ref().map(SigningKey::public_key);
    let roster = Roster::sorted(&pubs).unwrap();
    keys.sort_by_key(|key| key.public_key().to_bytes());
    let ordered = keys.each_ref().map(SigningKey::public_key);
    assert_eq!(
        ordered.as_slice(),
        roster.signing_keys().collect::<Vec<_>>()
    );
    assert_eq!(
        roster.public_key(),
        Roster::new(&ordered).unwrap().public_key()
    );
    let msg = [31; 32];
    let sessions = keys.each_ref().map(|k| roster.start(k, msg).unwrap());
    let pairs = sessions.each_ref().map(|s| s.public_nonce());
    let shares = sessions.map(|s| s.sign(&pairs).unwrap());
    for (i, s) in shares.iter().enumerate() {
        roster.verify_share(&msg, &pairs, i, s).unwrap();
        assert!(roster.verify_share(&msg, &pairs, (i + 1) % 3, s).is_err());
    }
    assert!(
        roster
            .verify_share(&msg, &pairs, usize::MAX, &shares[0])
            .is_err()
    );
    assert!(roster.verify_share(&msg, &pairs, 0, &[255; 66]).is_err());
}

#[test]
fn all_zero_peer_pair_is_finite() {
    let a = key(3);
    let r = Roster::new(&[a.public_key(), key(5).public_key()]).unwrap();
    let msg = [8; 32];
    let session = r.start(&a, msg).unwrap();
    let pairs = [session.public_nonce(), [0; 132]];
    let s = session.sign(&pairs).unwrap();
    r.verify_share(&msg, &pairs, 0, &s).unwrap();
}

#[test]
fn compact_transport_preserves_v4_and_rejects_aliases() {
    use p521_bitcoin::compact::CompactSignature;
    let sig: [u8; 132] = vector("signature").try_into().unwrap();
    let short = CompactSignature::from_signature(&sig).unwrap().to_bytes();
    assert_eq!(short[0], sig[0] | (sig[66] << 1));
    let restored = CompactSignature::from_bytes(&short).unwrap().to_signature();
    assert_eq!(sig, restored);
    key(3).public_key().verify(b"libp521", &restored).unwrap();
    for bit in 2..=6 {
        let mut bad = short;
        bad[0] |= 1 << bit;
        assert!(CompactSignature::from_bytes(&bad).is_err());
    }
    let mut bad = short;
    bad[0] |= 2;
    bad[66..].fill(255);
    assert_eq!(CompactSignature::from_bytes(&bad), Err(Error::Scalar));
    let mut bad = sig;
    bad[0] |= 2;
    assert!(CompactSignature::from_signature(&bad).is_err());
}
