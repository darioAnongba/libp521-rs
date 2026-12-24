// Test-only portable v4 consumer. Keep every response byte marked until
// after self-verification. Exercise seed and auxiliary inputs separately.
use hashstone_fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, P521, PrivateNode, SigningKey, Work, verify};

fn private<const N: usize>(mut bytes: [u8; N]) -> [u8; N] {
    ct_probe::secret(&mut bytes);
    bytes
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
    let mut work = Work::new();
    let mut storage = vec![0; CURVE_WORDS];
    let mut extra = vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let curve = curve.extend(&mut extra, &mut work).unwrap();
    let sign = |key: &SigningKey, aux: &[u8; 32], work: &mut Work| {
        let sig = key.sign(&curve, work, b"synthetic", aux).unwrap();
        let bits = ct_probe::marked(&sig);
        assert!(bits[..66].iter().all(|&b| b == 0));
        assert!(bits[67..].iter().all(|&b| b != 0));
        let pk = key.public_key(&curve, work).unwrap();
        assert!(verify(
            &curve,
            work,
            &pk,
            b"synthetic",
            &ct_probe::public(sig)
        ));
    };
    let key = SigningKey::from_bytes(&[1; 66]).unwrap();
    sign(&key, &private([9; 32]), &mut work);
    let key = SigningKey::from_bytes(&private([1; 66])).unwrap();
    sign(&key, &[1; 32], &mut work);
    protocols(&curve, &mut work);
    let mut node = PrivateNode::master(&private([7; 64])).unwrap();
    for index in [0x8000_0007, 42] {
        node = node.child(&curve, &mut work, index).unwrap();
        let raw = node.to_private();
        let bits = ct_probe::marked(&raw.0);
        assert!(bits[..16].iter().all(|&b| b == 0));
        assert!(bits[16..80].iter().all(|&b| b != 0));
        assert!(bits[81..].iter().all(|&b| b != 0));
        let restored = PrivateNode::from_private(&raw.0).unwrap();
        sign(restored.key(), &[4; 32], &mut work);
    }
}

mod fixture {
    include!(concat!(env!("CARGO_MANIFEST_DIR"), "/fixture.rs"));
}

fn protocols(c: &hashstone_fastp::Extra<'_, 66>, w: &mut Work) {
    use fixture::{Fixture, number};
    use hashstone_fastp::{
        PublicKey,
        adaptor::{AdaptorSecret, PreSignature},
        musig2::{Reservation, Roster},
    };
    let msg = number(9);
    let a = SigningKey::from_bytes(&private(number::<66>(3))).unwrap();
    let b = SigningKey::from_bytes(&number::<66>(5)).unwrap();
    let pk = a.public_key(c, w).unwrap();
    let key = PublicKey::parse(c, w, &pk).unwrap();
    let secret = AdaptorSecret::from_bytes(&private(number::<66>(7))).unwrap();
    let tp = secret.point(c, w).unwrap();
    let adaptor = PublicKey::parse(c, w, &tp).unwrap();
    for (signer, aux) in [(&a, [1; 32]), (&b, private([2; 32]))] {
        let pre = signer.pre_sign(c, w, &msg, &adaptor, &aux).unwrap();
        let marks = ct_probe::marked(pre.as_bytes());
        assert!(marks[..66].iter().all(|&b| b == 0));
        assert!(marks[67..].iter().all(|&b| b != 0));
    }
    let pre = a.pre_sign(c, w, &msg, &adaptor, &[3; 32]).unwrap();
    let wire = ct_probe::public(*pre.as_bytes());
    let pre = PreSignature::parse(c, w, &wire).unwrap();
    let sig = pre.adapt(c, w, &key, &msg, &adaptor, &secret).unwrap();
    assert!(ct_probe::marked(&sig)[67..].iter().all(|&b| b != 0));
    assert!(verify(c, w, &pk, &msg, &ct_probe::public(sig)));

    let second = b.public_key(c, w).unwrap();
    let roster = Roster::new(c, w, [pk, second]).unwrap();
    for i in 0..3 {
        // Isolate the secret scalar in the first signer and entropy in the second.
        let mut x = fixture::fresh(30 + i);
        let mut y = Fixture(Some(private(number(40 + i))));
        let left = roster.start(c, w, &a, msg, &mut x).unwrap();
        let right = match i {
            0 => roster.start(c, w, &b, msg, &mut y).unwrap(),
            1 => roster.preprocess(c, w, &b, &mut y).unwrap().bind(msg),
            _ => Reservation::new(c, w, &b, &mut y)
                .unwrap()
                .claim(&roster)
                .unwrap()
                .bind(msg),
        };
        let pairs = [left.public_nonce(), right.public_nonce()];
        for pair in &pairs {
            assert!(ct_probe::marked(pair).iter().all(|&v| v == 0));
        }
        let shares = [left, right].map(|s| {
            let z = s.sign(c, w, &pairs).unwrap();
            assert!(ct_probe::marked(&z)[1..].iter().all(|&v| v != 0));
            ct_probe::public(z)
        });
        assert!(roster.combine(c, w, &msg, &pairs, &shares).is_some());
    }
}
