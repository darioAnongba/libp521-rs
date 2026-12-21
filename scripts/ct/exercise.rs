use super::{Scalar, check_scalar, check_signature, private};
use draft::{
    SigningKey,
    adaptor::AdaptorSecret,
    hd::{Extended, HARDENED, Node},
    musig2::{Reservation, Roster},
};

// Isolate each entropy source. A marked signing key could otherwise
// hide a missing annotation on auxiliary data or OS nonce randomness.
fn isolated_sources() {
    let msg = [9; 32];
    let key = SigningKey::from_bytes(&[1; 66]).unwrap();
    let aux = private([7; 32]);
    check_signature(&key.sign(&msg, &aux).unwrap());
    let mut dedicated = [0; 66];
    dedicated[65] = 7;
    let t = AdaptorSecret::from_bytes(&private(dedicated)).unwrap();
    check_signature(&key.pre_sign(&msg, t.point(), &aux).unwrap().to_bytes());
    let pre = key.pre_sign(&msg, t.point(), &[0; 32]).unwrap();
    let completed = pre.adapt(key.public_key(), &msg, t.point(), &t).unwrap();
    check_signature(&completed);

    let mut other = [1; 66];
    other[65] = 2;
    let peer = SigningKey::from_bytes(&other).unwrap();
    let roster = Roster::new(&[key.public_key(), peer.public_key()]).unwrap();
    for session in [
        roster.start(&key, msg).unwrap(),
        roster.preprocess(&key).unwrap().bind(msg),
        Reservation::new(&key)
            .unwrap()
            .claim(&roster)
            .unwrap()
            .bind(msg),
    ] {
        let pairs = [
            session.public_nonce(),
            roster.start(&peer, msg).unwrap().public_nonce(),
        ];
        check_scalar(&session.sign(&pairs).unwrap());
    }
}

// Only one byte is undefined. Neither a marked key nor the adaptor point
// can supply the marks required in the unreleased responses.
fn auxiliary_endpoints() {
    let key = SigningKey::from_bytes(&[1; 66]).unwrap();
    let mut dedicated = [0; 66];
    dedicated[65] = 11;
    let point = AdaptorSecret::from_bytes(&dedicated).unwrap().point();
    for i in [0, 31] {
        let mut aux = [7; 32];
        ct_probe::secret::<1>((&mut aux[i..=i]).try_into().unwrap());
        let marks = ct_probe::marked(&aux);
        assert_eq!(marks, std::array::from_fn(|j| if j == i { 255 } else { 0 }));
        check_signature(&key.sign(b"endpoint", &aux).unwrap());
        let pre = key.pre_sign(b"endpoint", point, &aux).unwrap();
        check_signature(&pre.to_bytes());
    }
}

// Keep the response private through the same parser and equation used by
// self-verification. Invalid inputs must fail at their expected boundary.
fn response_boundaries() {
    use p521_bitcoin::Error;
    let key = SigningKey::from_bytes(&[1; 66]).unwrap();
    let msg = b"response bounds";
    let sig = key.sign(msg, &[0; 32]).unwrap();
    let verifier = key.prepare_verifier();
    let last: [u8; 66] = (-Scalar::ONE).to_bytes().into();
    let mut order = last;
    order[65] += 1;
    for (bytes, expected) in [
        ([0; 66], Error::Verification),
        (last, Error::Verification),
        (order, Error::Scalar),
    ] {
        let response = private(bytes);
        let mut candidate = sig;
        let n = candidate.len();
        if n == 131 {
            candidate[0] = (candidate[0] & !2) | ((response[0] & 1) << 1);
        } else {
            candidate[66] = response[0];
        }
        candidate[n - 65..].copy_from_slice(&response[1..]);
        check_signature(&candidate);
        let expected = Err(expected);
        assert_eq!(verifier.verify(msg, &candidate), expected);
        assert_eq!(key.public_key().verify(msg, &candidate), expected);
    }
}

// Isolate the two secret inputs to the HD importer. The normal child tweak
// uses the chain and parent point. Hardened derivation uses the scalar.
fn envelope_sources() {
    let root = Node::master(&[8; 32]).unwrap();
    for (chain, key) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut input = root.to_private();
        if chain {
            ct_probe::secret::<64>((&mut input[16..80]).try_into().unwrap());
        }
        if key {
            ct_probe::secret::<66>((&mut input[80..]).try_into().unwrap());
        }
        assert!(Node::from_public(&input).is_err());
        let node = Node::from_private(&input).unwrap();
        let exported = ct_probe::marked(&*node.to_private());
        assert_eq!(exported[..16], [0; 16]);
        let mask = if chain { 255 } else { 0 };
        assert_eq!(exported[16..80], [mask; 64]);
        assert!(exported[81..].iter().all(|&v| (v != 0) == key));

        let public = ct_probe::marked(&node.neuter().to_public());
        assert_eq!(public[..16], [0; 16]);
        assert_eq!(public[16..80], [mask; 64]);
        assert_eq!(public[80..], [0; 66]);

        for index in [7, HARDENED + 7] {
            let child = node.child(index).unwrap();
            let marks = ct_probe::marked(&*child.to_private());
            assert_eq!(marks[..16], [0; 16]);
            let chain_marked = chain || (key && index >= HARDENED);
            assert!(marks[16..80].iter().all(|&v| (v != 0) == chain_marked));
            assert!(marks[81..].iter().all(|&v| (v != 0) == (chain || key)));
        }
    }
    let mut bad = root.to_private();
    bad[80..].fill(0);
    ct_probe::secret::<66>((&mut bad[80..]).try_into().unwrap());
    assert!(Node::from_private(&bad).is_err());
}

pub(super) fn run() {
    check_scalar(&SigningKey::generate().unwrap().to_bytes());
    isolated_sources();
    auxiliary_endpoints();
    response_boundaries();
    envelope_sources();
    let last: [u8; 66] = (-Scalar::ONE).to_bytes().into();
    check_scalar(&SigningKey::from_bytes(&private(last)).unwrap().to_bytes());
    let mut order = last;
    order[65] += 1;
    for bad in [[0; 66], order, [255; 66]] {
        assert!(SigningKey::from_bytes(&private(bad)).is_err());
    }
    for byte in [1, 0x55, 0xfe] {
        let mut bytes = [byte; 66];
        bytes[0] &= 1;
        let signer = SigningKey::from_bytes(&private(bytes)).unwrap();
        check_scalar(&signer.to_bytes());
        let pk = signer.public_key();
        assert_eq!(ct_probe::marked(&pk.to_bytes()), [0; 66]);
        let msg = [7; 32];
        let aux = [byte; 32];
        let sig = signer.sign(&msg, &aux).unwrap();
        check_signature(&sig);
        pk.verify(&msg, &sig).unwrap();
        // Mark the message to exercise challenge selection independent
        // of the marked response. Preparation uses only a released point.
        let marked_msg = private(msg);
        pk.verify(&marked_msg, &sig).unwrap();
        let verifier = signer.prepare_verifier();
        verifier.verify(&marked_msg, &sig).unwrap();
        let repeated = signer.sign(&marked_msg, &aux).unwrap();
        check_signature(&repeated);
        verifier.verify(&marked_msg, &repeated).unwrap();

        let mut dedicated = [0; 66];
        dedicated[65] = 3;
        let t = AdaptorSecret::from_bytes(&private(dedicated)).unwrap();
        let point = t.point();
        let pre = signer.pre_sign(&msg, point, &aux).unwrap();
        check_signature(&pre.to_bytes());
        let mut other = [1; 66];
        other[65] ^= 1;
        let wrong = AdaptorSecret::from_bytes(&private(other)).unwrap();
        assert!(pre.adapt(pk, &msg, point, &wrong).is_err());
        let completed = pre.adapt(pk, &msg, point, &t).unwrap();
        check_signature(&completed);
        let recovered = pre.extract(pk, &msg, point, &completed).unwrap();
        check_scalar(&recovered.to_bytes());

        let node = Node::master(&private([byte; 32]))
            .unwrap()
            .child(HARDENED)
            .unwrap();
        let imported = Node::from_private(&node.to_private())
            .unwrap()
            .child(0)
            .unwrap();
        check_scalar(&imported.extended().key.to_bytes());
        let master = Extended::master(&private([byte; 64])).unwrap();
        let hard = master.child(HARDENED + 7).unwrap();
        let child = hard.child(42).unwrap();
        for node in [&master, &hard, &child] {
            check_scalar(&node.key.to_bytes());
            assert!(ct_probe::marked(&node.chain).iter().all(|&v| v != 0));
        }
        let _ = hard.neuter().child(42).unwrap();

        let keys = [&signer, &hard.key, &child.key];
        let roster = Roster::new(&keys.map(SigningKey::public_key)).unwrap();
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
        shares.iter().for_each(check_scalar);
        roster.prepare_verifier();
        check_signature(&roster.combine(&msg, &pairs, &shares).unwrap());
    }
}
