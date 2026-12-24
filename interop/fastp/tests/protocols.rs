#[path = "../checks/fixture.rs"]
mod fixture;
use fixture::{fresh, number};
use hashstone_fastp::{
    CURVE_WORDS, Cpu, EXTRA_WORDS, Extra, P521, PublicKey, SigningKey, Work,
    adaptor::{AdaptorSecret, PreSignature},
    musig2::{Reservation, Roster, Session},
    verify,
};

fn run(f: impl FnOnce(&Extra<'_, 66>, &mut Work)) {
    let mut w = Work::new();
    let mut a = vec![0; CURVE_WORDS];
    let mut b = vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut a, &mut w, Cpu::detect()).unwrap();
    let c = curve.extend(&mut b, &mut w).unwrap();
    f(&c, &mut w);
}

fn field<const N: usize>(text: &str, name: &str) -> [u8; N] {
    let hex = text
        .lines()
        .map(|line| line.split_once(' ').unwrap())
        .find(|(k, _)| *k == name)
        .unwrap()
        .1;
    assert_eq!(hex.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}

fn key(n: u8) -> SigningKey {
    SigningKey::from_bytes(&number::<66>(n)).unwrap()
}

#[test]
fn adaptor_vectors_and_failures() {
    let text = include_str!("adaptor.txt");
    run(|c, w| {
        let signer = key(3);
        let pk = field::<66>(text, "public");
        let p = PublicKey::parse(c, w, &pk).unwrap();
        for (parity, label) in ["even", "odd"].into_iter().enumerate() {
            let t = field::<66>(text, &format!("{label}.secret"));
            let tp = field::<66>(text, &format!("{label}.adaptor"));
            let token = AdaptorSecret::from_bytes(&t).unwrap();
            assert_eq!(token.point(c, w), Some(tp));
            let adaptor = PublicKey::parse(c, w, &tp).unwrap();
            let msg = b"libp521";
            let pre = signer.pre_sign(c, w, msg, &adaptor, &number(4)).unwrap();
            assert_eq!(
                pre.as_bytes(),
                &field(text, &format!("{label}.presignature"))
            );
            assert_eq!(pre.as_bytes()[0] >> 7, parity as u8);
            let parsed = PreSignature::parse(c, w, pre.as_bytes()).unwrap();
            assert!(parsed.verify(c, w, &p, msg, &adaptor));
            let sig = parsed.adapt(c, w, &p, msg, &adaptor, &token).unwrap();
            assert_eq!(sig, field(text, &format!("{label}.signature")));
            assert_eq!(
                parsed
                    .extract(c, w, &p, msg, &adaptor, &sig)
                    .unwrap()
                    .as_bytes(),
                &t
            );
            assert!(verify(c, w, &pk, msg, &sig));
            assert!(!verify(c, w, &pk, msg, pre.as_bytes()));
            assert!(!parsed.verify(c, w, &p, b"changed", &adaptor));
            assert!(!parsed.verify(c, w, &adaptor, msg, &p));
            assert!(
                parsed
                    .adapt(
                        c,
                        w,
                        &p,
                        msg,
                        &adaptor,
                        &AdaptorSecret::from_bytes(&number::<66>(19)).unwrap()
                    )
                    .is_none()
            );
            assert!(
                parsed
                    .extract(c, w, &p, b"changed", &adaptor, &sig)
                    .is_none()
            );
            assert!(parsed.extract(c, w, &p, msg, &p, &sig).is_none());
            assert!(
                parsed
                    .extract(c, w, &p, msg, &adaptor, &sig[..131])
                    .is_none()
            );
            assert!(PreSignature::parse(c, w, &sig[..131]).is_none());
            let mut invalid = *pre.as_bytes();
            invalid[66..].fill(255);
            assert!(PreSignature::parse(c, w, &invalid).is_none());
            invalid = *pre.as_bytes();
            invalid[0] |= 2;
            assert!(PreSignature::parse(c, w, &invalid).is_none());
            for (i, m) in [(0, 0x80), (131, 1)] {
                let mut altered = sig;
                altered[i] ^= m;
                assert!(parsed.extract(c, w, &p, msg, &adaptor, &altered).is_none());
                altered = *pre.as_bytes();
                altered[i] ^= m;
                let changed = PreSignature::parse(c, w, &altered).unwrap();
                assert!(!changed.verify(c, w, &p, msg, &adaptor));
                assert!(changed.adapt(c, w, &p, msg, &adaptor, &token).is_none());
            }
        }
        assert!(AdaptorSecret::from_bytes(&[0; 66]).is_none());
    })
}

#[test]
fn pinned_sessions() {
    run(|c, w| {
        let keys = [key(3), key(5)];
        let pks = keys.each_ref().map(|k| k.public_key(c, w).unwrap());
        let msg = number(1);
        for (seed, text) in [
            (8, include_str!("session.txt")),
            (10, include_str!("preprocess.txt")),
            (12, include_str!("tweaked.txt")),
        ] {
            let mut group = Roster::new(c, w, pks).unwrap();
            if seed == 12 {
                group = group.with_tweaks(c, w, &[number(7), number(11)]).unwrap();
            }
            assert_eq!(group.public_key(), &field(text, "aggregate"));
            let sessions = [0, 1].map(|i| {
                let mut rng = fresh(seed + i as u8);
                let session = match (seed, i) {
                    (10, _) => group
                        .preprocess(c, w, &keys[i], &mut rng)
                        .unwrap()
                        .bind(msg),
                    (12, 0) => Reservation::new(c, w, &keys[i], &mut rng)
                        .unwrap()
                        .claim(&group)
                        .unwrap()
                        .bind(msg),
                    _ => group.start(c, w, &keys[i], msg, &mut rng).unwrap(),
                };
                assert!(rng.0.is_none());
                session
            });
            let pairs = sessions.each_ref().map(Session::public_nonce);
            assert_eq!(pairs, [field(text, "nonceA"), field(text, "nonceB")]);
            let shares = sessions.map(|s| s.sign(c, w, &pairs).unwrap());
            assert_eq!(shares, [field(text, "shareA"), field(text, "shareB")]);
            for i in 0..2 {
                assert!(group.verify_share(c, w, &msg, &pairs, i, &shares[i]));
                assert!(!group.verify_share(c, w, &msg, &pairs, i, &shares[1 - i]));
            }
            let sig = group.combine(c, w, &msg, &pairs, &shares).unwrap();
            assert_eq!(sig, field(text, "combined"));
            assert!(verify(c, w, group.public_key(), &msg, &sig));
        }
    })
}

#[test]
fn sorted_three_party_and_rejections() {
    run(|c, w| {
        let keys = [key(3), key(5), key(9)];
        let pks = keys.each_ref().map(|k| k.public_key(c, w).unwrap());
        assert!(Roster::new(c, w, [pks[0]]).is_none());
        assert!(Roster::new(c, w, [pks[0], pks[1], pks[0]]).is_none());
        assert!(Roster::new(c, w, [pks[0], [255; 66]]).is_none());
        assert!(
            Roster::new(c, w, pks)
                .unwrap()
                .with_tweaks(c, w, &[[255; 66]])
                .is_none()
        );
        let group = Roster::sorted(c, w, pks).unwrap();
        assert!(group.signing_keys().is_sorted());
        let msg = number(9);
        let outsider = key(7);
        assert!(group.start(c, w, &outsider, msg, &mut fresh(4)).is_none());
        assert!(
            Reservation::new(c, w, &outsider, &mut fresh(17))
                .unwrap()
                .claim(&group)
                .is_none()
        );
        let mut fail = fixture::Fixture(None);
        assert!(group.start(c, w, &keys[0], msg, &mut fail).is_none());
        assert!(group.preprocess(c, w, &keys[0], &mut fail).is_none());
        assert!(Reservation::new(c, w, &keys[0], &mut fail).is_none());
        let [a, b, d] = group
            .signing_keys()
            .map(|pk| pks.iter().position(|k| k == &pk).unwrap());
        let start = |w: &mut Work, i: usize, seed: u8| {
            group.start(c, w, &keys[i], msg, &mut fresh(seed)).unwrap()
        };
        let sessions = [start(w, a, 30), start(w, b, 31), start(w, d, 32)];
        let pairs = sessions.each_ref().map(Session::public_nonce);
        let shares = sessions.map(|s| s.sign(c, w, &pairs).unwrap());
        let sig = group.combine(c, w, &msg, &pairs, &shares).unwrap();
        assert!(verify(c, w, group.public_key(), &msg, &sig));
        assert!(group.combine(c, w, &msg, &pairs[..2], &shares).is_none());
        assert!(group.combine(c, w, &msg, &pairs, &shares[..2]).is_none());
        assert!(group.combine(c, w, &number(8), &pairs, &shares).is_none());
        assert!(!group.verify_share(c, w, &msg, &pairs, 3, &shares[0]));
        assert!(!group.verify_share(c, w, &msg, &pairs, 0, &[255; 66]));
        assert!(start(w, a, 33).sign(c, w, &pairs).is_none());
        let mut bad = pairs;
        bad[1] = bad[0];
        assert!(group.combine(c, w, &msg, &bad, &shares).is_none());
        bad = pairs;
        bad[2][66] |= 0x40;
        assert!(group.combine(c, w, &msg, &bad, &shares).is_none());
        bad = pairs;
        bad.swap(0, 1);
        assert!(group.combine(c, w, &msg, &bad, &shares).is_none());
        let mut wrong = shares;
        wrong[1][65] ^= 1;
        assert!(group.combine(c, w, &msg, &pairs, &wrong).is_none());
        wrong[1] = [255; 66];
        assert!(group.combine(c, w, &msg, &pairs, &wrong).is_none());
    })
}
