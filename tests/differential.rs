//! Compare the default wallet to the frozen RustCrypto wallet using synthetic keys.
//! Never treat either implementation as a source of replacement fixtures.

macro_rules! compare_draft {
    ($draft:ident) => {
        mod $draft {
            use p521_bitcoin::$draft as wallet;
            use p521_reference::$draft as reference;

            #[test]
            fn keys_envelopes_and_signatures() {
                for n in 32..=64 {
                    let seed = vec![n as u8; n];
                    let mut a = wallet::hd::Node::master(&seed).unwrap();
                    let mut b = reference::hd::Node::master(&seed).unwrap();
                    for index in [0, u32::MAX, 0x8000_0000, 0x7fff_ffff, 42] {
                        if index < wallet::hd::HARDENED {
                            let watch = a.neuter().child(index).unwrap();
                            let other = b.neuter().child(index).unwrap();
                            assert_eq!(watch.to_public(), other.to_public());
                        }
                        a = a.child(index).unwrap();
                        b = b.child(index).unwrap();
                        assert_eq!(*a.to_private(), *b.to_private());
                        assert_eq!(a.neuter().to_public(), b.neuter().to_public());
                    }
                    let (key, old) = (&a.extended().key, &b.extended().key);
                    let (pk, opk) = (key.public_key(), old.public_key());
                    assert_eq!(pk.to_compressed(), opk.to_compressed());
                    let msg = vec![n as u8; [0, 1, 32, 135, 136, 137, 1024][n % 7]];
                    let aux = [n as u8; 32];
                    let sig = key.sign(&msg, &aux).unwrap();
                    assert_eq!(sig, old.sign(&msg, &aux).unwrap());
                    key.prepare_verifier().verify(&msg, &sig).unwrap();
                    let mut bad = sig;
                    bad[n] ^= 0x80;
                    assert!(key.prepare_verifier().verify(&msg, &bad).is_err());
                    assert!(opk.verify(&msg, &bad).is_err());

                    let raw = *wallet::hd::Node::master(&seed)
                        .unwrap()
                        .extended()
                        .key
                        .to_bytes();
                    let t = wallet::adaptor::AdaptorSecret::from_bytes(&raw).unwrap();
                    let ot = reference::adaptor::AdaptorSecret::from_bytes(&raw).unwrap();
                    let pre = key.pre_sign(&msg, t.point(), &aux).unwrap();
                    let opre = old.pre_sign(&msg, ot.point(), &aux).unwrap();
                    assert_eq!(pre.to_bytes(), opre.to_bytes());
                    let completed = pre.adapt(pk, &msg, t.point(), &t).unwrap();
                    assert_eq!(completed, opre.adapt(opk, &msg, ot.point(), &ot).unwrap());
                    assert_eq!(
                        *pre.extract(pk, &msg, t.point(), &completed)
                            .unwrap()
                            .to_bytes(),
                        *opre
                            .extract(opk, &msg, ot.point(), &completed)
                            .unwrap()
                            .to_bytes()
                    );
                    for changed in [false, true] {
                        let m = if changed { b"changed".as_slice() } else { &msg };
                        let a = [
                            wallet::batch::Item {
                                key: pk,
                                message: &msg,
                                signature: &sig,
                            },
                            wallet::batch::Item {
                                key: pk,
                                message: m,
                                signature: &completed,
                            },
                        ];
                        let b = [
                            reference::batch::Item {
                                key: opk,
                                message: &msg,
                                signature: &sig,
                            },
                            reference::batch::Item {
                                key: opk,
                                message: m,
                                signature: &completed,
                            },
                        ];
                        assert_eq!(wallet::batch::verify(&a).is_ok(), !changed);
                        assert_eq!(reference::batch::verify(&b).is_ok(), !changed);
                    }
                }
            }

            #[test]
            fn mixed_signers() {
                for i in 1..=12 {
                    let a = wallet::hd::Extended::master(&[i; 32]).unwrap().key;
                    let b = reference::hd::Extended::master(&[i + 12; 32]).unwrap().key;
                    let keys = [a.public_key().to_bytes(), b.public_key().to_bytes()];
                    let xs = keys.map(|p| wallet::PublicKey::from_bytes(&p).unwrap());
                    let ys = keys.map(|p| reference::PublicKey::from_bytes(&p).unwrap());
                    let (mut x, mut y) = if i % 2 == 0 {
                        (
                            wallet::musig2::Roster::sorted(&xs).unwrap(),
                            reference::musig2::Roster::sorted(&ys).unwrap(),
                        )
                    } else {
                        (
                            wallet::musig2::Roster::new(&xs).unwrap(),
                            reference::musig2::Roster::new(&ys).unwrap(),
                        )
                    };
                    if i % 4 != 0 {
                        let tweaks = [[0; 66], [1; 66]];
                        x = x.with_tweaks(&tweaks).unwrap();
                        y = y.with_tweaks(&tweaks).unwrap();
                    }
                    x.prepare_verifier();
                    y.prepare_verifier();
                    assert_eq!(x.public_key().to_bytes(), y.public_key().to_bytes());
                    let msg = [i; 32];
                    let left = match i % 3 {
                        0 => x.start(&a, msg).unwrap(),
                        1 => x.preprocess(&a).unwrap().bind(msg),
                        _ => wallet::musig2::Reservation::new(&a)
                            .unwrap()
                            .claim(&x)
                            .unwrap()
                            .bind(msg),
                    };
                    let right = y.start(&b, msg).unwrap();
                    let index = x
                        .signing_keys()
                        .position(|key| key == a.public_key())
                        .unwrap();
                    let mut pairs = [left.public_nonce(), right.public_nonce()];
                    pairs.swap(0, index);
                    let mut shares = [left.sign(&pairs).unwrap(), right.sign(&pairs).unwrap()];
                    shares.swap(0, index);
                    let sig = x.combine(&msg, &pairs, &shares).unwrap();
                    assert_eq!(sig, y.combine(&msg, &pairs, &shares).unwrap());
                    shares[index][65] ^= 1;
                    assert!(x.combine(&msg, &pairs, &shares).is_err());
                    assert!(y.combine(&msg, &pairs, &shares).is_err());
                }
            }
        }
    };
}

compare_draft!(v4);
compare_draft!(v5);
compare_draft!(v6);

#[test]
fn shared_prepared_key_and_independent_thread_workspaces() {
    let signer = p521_bitcoin::SigningKey::from_bytes(&[1; 66]).unwrap();
    let verifier = signer.prepare_verifier();
    let other = p521_reference::SigningKey::from_bytes(&[1; 66]).unwrap();
    std::thread::scope(|scope| {
        for i in 0..8 {
            let key = &signer;
            let reference = &other;
            scope.spawn(move || {
                for j in 0..8 {
                    let msg = [i, j];
                    let sig = key.sign(&msg, &[j; 32]).unwrap();
                    verifier.verify(&msg, &sig).unwrap();
                    assert_eq!(sig, reference.sign(&msg, &[j; 32]).unwrap());
                }
            });
        }
    });
}
