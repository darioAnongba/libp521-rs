use p521_bitcoin::{
    SigningKey,
    adaptor::AdaptorSecret,
    hd::{Extended, HARDENED, Node},
    musig2::{Reservation, Roster},
};

fn private<const N: usize>(mut value: [u8; N]) -> [u8; N] {
    ct_probe::secret(&mut value);
    value
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("control") {
        if private([1])[0] != 0 {
            println!("control");
        }
        // Force a memory read using an undefined address bit. The array
        // spans every u8 index, so this cannot trip a bounds check.
        let table = std::hint::black_box([0u8; 256]);
        std::hint::black_box(table[usize::from(private([42])[0])]);
        return;
    }

    let _ = SigningKey::generate().unwrap();
    for bad in [[0; 66], [255; 66]] {
        assert!(SigningKey::from_bytes(&private(bad)).is_err());
    }
    for byte in [1, 0x55, 0xfe] {
        let mut bytes = [byte; 66];
        bytes[0] &= 1;
        let signer = SigningKey::from_bytes(&private(bytes)).unwrap();
        let pk = signer.public_key();
        let msg = [7; 32];
        let aux = private([byte; 32]);
        let sig = signer.sign(&msg, &aux).unwrap();
        pk.verify(&msg, &sig).unwrap();

        let t = AdaptorSecret::from_bytes(&private([1; 66])).unwrap();
        let point = t.point();
        let pre = signer.pre_sign(&msg, point, &aux).unwrap();
        let mut other = [1; 66];
        other[65] ^= 1;
        let wrong = AdaptorSecret::from_bytes(&private(other)).unwrap();
        assert!(pre.adapt(pk, &msg, point, &wrong).is_err());
        let completed = pre.adapt(pk, &msg, point, &t).unwrap();
        let _ = pre.extract(pk, &msg, point, &completed).unwrap();

        let node = Node::master(&private([byte; 32]))
            .unwrap()
            .child(HARDENED)
            .unwrap();
        let _ = Node::from_private(&node.to_private())
            .unwrap()
            .child(0)
            .unwrap();
        let master = Extended::master(&private([byte; 64])).unwrap();
        let hard = master.child(HARDENED + 7).unwrap();
        let child = hard.child(42).unwrap();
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
        let shares = sessions.map(|s| s.sign(&pairs).unwrap());
        roster.combine(&msg, &pairs, &shares).unwrap();
    }
}
