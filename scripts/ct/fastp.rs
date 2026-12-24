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
