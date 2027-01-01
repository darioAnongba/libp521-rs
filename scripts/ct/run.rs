use secp521r1::{
    NonceXof, SecretKey, Signature,
    adaptor::AdaptorSecret,
    hd::{Extended, HARDENED, Node},
    musig2::{Reservation, Roster},
};

fn private<const N: usize>(mut value: [u8; N]) -> [u8; N] {
    ct_probe::secret(&mut value);
    value
}

fn check_raw_scalar(bytes: &[u8; 66]) {
    assert!(ct_probe::marked(bytes)[1..].iter().all(|&v| v != 0));
}

fn check_typed_seckey(bytes: &[u8; 66]) {
    let marks = ct_probe::marked(bytes);
    // Bit 2 (0x04) carries s_520; all other header bits are fixed (0x10).
    assert_eq!(marks[0] & !0x04, 0);
    assert!(marks[1..].iter().all(|&v| v != 0));
}

fn check_signature(sig: &Signature) {
    let marks = ct_probe::marked(sig.as_bytes());
    // Header layout: 0001_1[s_520:2][y_0:1][x_520:0]. Only bit 2 (0x04) may carry taint.
    assert_eq!(marks[0], 0x04);
    assert_eq!(marks[1..66], [0; 65]);
    assert!(marks[66..].iter().all(|&v| v != 0));
}

fn check_presignature(bytes: &[u8; 132]) {
    let marks = ct_probe::marked(bytes);
    assert_eq!(marks[..66], [0; 66]);
    assert!(marks[67..].iter().all(|&v| v != 0));
}

fn test_core_signing() {
    check_typed_seckey(&SecretKey::generate().unwrap().to_bytes());

    // Invalid secret key rejections on tainted inputs.
    let order = [
        0x14, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xfa, 0x51, 0x86, 0x87, 0x83, 0xbf, 0x2f, 0x96, 0x6b, 0x7f, 0xcc, 0x01,
        0x48, 0xf7, 0x09, 0xa5, 0xd0, 0x3b, 0xb5, 0xc9, 0xb8, 0x89, 0x9c, 0x47, 0xae, 0xbb, 0x6f,
        0xb7, 0x1e, 0x91, 0x38, 0x64, 0x09,
    ];
    let mut zero_typed = [0u8; 66];
    zero_typed[0] = 0x10;
    for bad in [zero_typed, order, [0xff; 66]] {
        assert!(SecretKey::from_bytes(&private(bad)).is_err());
    }

    // Isolate aux_rand taint with an unmarked secret key.
    let unmarked = SecretKey::from_scalar_bytes(&[1; 66]).unwrap();
    for i in [0, 31] {
        let mut aux = [7u8; 32];
        ct_probe::secret::<1>((&mut aux[i..=i]).try_into().unwrap());
        for xof in [NonceXof::XSha256, NonceXof::CShake128, NonceXof::Shake128] {
            let sig = unmarked.sign_with_xof(b"aux-endpoint", &aux, xof).unwrap();
            check_signature(&sig);
        }
    }

    for byte in [1u8, 0x55, 0xfe] {
        let mut raw = [byte; 66];
        raw[0] &= 1;
        let sk = SecretKey::from_scalar_bytes(&private(raw)).unwrap();
        check_raw_scalar(&sk.to_scalar_bytes());
        check_typed_seckey(&sk.to_bytes());
        let pk = sk.public_key();
        assert_eq!(ct_probe::marked(&pk.to_bytes()), [0; 66]);

        let msg = [7u8; 32];
        let aux = [byte; 32];
        for xof in [NonceXof::XSha256, NonceXof::CShake128, NonceXof::Shake128] {
            let sig = sk.sign_with_xof(&msg, &aux, xof).unwrap();
            check_signature(&sig);
        }

        // Prepared signing path keeps `s` secret through self-verification.
        let _ = sk.prepare_verifier();
        let sig_prep = sk.sign_with_aux(&msg, &aux).unwrap();
        check_signature(&sig_prep);

        // Secret key tweaking.
        let mut tweak = [0u8; 66];
        tweak[65] = 9;
        let tweaked = sk.tweak_add(&tweak).unwrap();
        check_raw_scalar(&tweaked.to_scalar_bytes());
    }
}

fn test_experimental() {
    let sk = SecretKey::from_scalar_bytes(&private([1; 66])).unwrap();
    let pk = sk.public_key();
    let msg = [9u8; 32];
    let aux = private([7u8; 32]);

    // Adaptor pre-sign, verify, adapt (wrong & right secret), extract.
    let mut dedicated = [0u8; 66];
    dedicated[65] = 7;
    let t = AdaptorSecret::from_scalar_bytes(&private(dedicated)).unwrap();
    let pre = sk.pre_sign(&msg, t.point(), &aux).unwrap();
    check_presignature(&pre.to_bytes());
    pre.verify(pk, &msg, t.point()).unwrap();
    let mut wrong_bytes = [0u8; 66];
    wrong_bytes[65] = 9;
    let wrong = AdaptorSecret::from_scalar_bytes(&private(wrong_bytes)).unwrap();
    assert!(pre.adapt(pk, &msg, t.point(), &wrong).is_err());
    let completed = pre.adapt(pk, &msg, t.point(), &t).unwrap();
    check_signature(&completed);
    let recovered = pre.extract(pk, &msg, t.point(), &completed).unwrap();
    check_raw_scalar(&recovered.to_scalar_bytes());

    // HD derivation and envelopes.
    let root = Node::<SecretKey>::master(&private([8u8; 32])).unwrap();
    let hard = root.child(HARDENED + 7).unwrap();
    let child = hard.child(42).unwrap();
    check_raw_scalar(&hard.extended().key.to_scalar_bytes());
    check_raw_scalar(&child.extended().key.to_scalar_bytes());
    assert!(
        ct_probe::marked(&child.extended().chain)
            .iter()
            .all(|&v| v != 0)
    );
    let ext = Extended::<SecretKey>::master(&private([3u8; 64])).unwrap();
    let _ = ext.child(HARDENED).unwrap().neuter().child(1).unwrap();

    // MuSig2.
    let keys = [&sk, &hard.extended().key, &child.extended().key];
    let roster = Roster::new(&keys.map(SecretKey::public_key)).unwrap();
    let sessions = [
        roster.start(keys[0], msg).unwrap(),
        roster.preprocess(keys[1]).unwrap().bind(msg),
        Reservation::new(keys[2])
            .unwrap()
            .claim(&roster)
            .unwrap()
            .bind(msg),
    ];
    let pairs = sessions.each_ref().map(|s| s.public_nonce());
    for pair in &pairs {
        assert_eq!(ct_probe::marked(pair), [0; 132]);
    }
    let shares = sessions.map(|s| s.sign(&pairs).unwrap());
    shares.iter().for_each(check_raw_scalar);
    let _ = roster.prepare_verifier();
    check_signature(&roster.combine(&msg, &pairs, &shares).unwrap());
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("control") {
        if private([1])[0] != 0 {
            println!("control");
        }
        let table = std::hint::black_box([0u8; 256]);
        std::hint::black_box(table[usize::from(private([42])[0])]);
        return;
    }

    assert_eq!(ct_probe::marked(&private([0; 8])), [255; 8]);
    assert_eq!(ct_probe::marked(&ct_probe::public(private([1; 8]))), [0; 8]);
    test_core_signing();
    test_experimental();
}
