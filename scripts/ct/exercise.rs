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

pub(super) fn run() {
    check_scalar(&SigningKey::generate().unwrap().to_bytes());
    isolated_sources();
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
        check_signature(&roster.combine(&msg, &pairs, &shares).unwrap());
    }
}
