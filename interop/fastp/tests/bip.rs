// Vector 0 from Brandon Black's P-521 Schnorr draft (BSD-2-Clause).
// https://github.com/bitcoin-hashstone/bips/blob/621d3bb8e3ccf8643a1313177a997361cb538d52/bip-p521-schnorr/test-vectors.csv
use hashstone_fastp::{
    CURVE_WORDS, Cpu, EXTRA_WORDS, Item, P521, PublicKey, PublicNode, Work, verify, verify_many,
};

fn bytes<const N: usize>(s: &str) -> [u8; N] {
    assert_eq!(s.len(), 2 * N);
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

#[test]
fn draft_signature_and_encodings() {
    let mut work = Work::new();
    let mut storage = vec![0; CURVE_WORDS];
    let mut extra = vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let verifier = curve.extend(&mut extra, &mut work).unwrap();
    let mut pk = bytes::<66>(
        "81A73D352443DE29195DD91D6A64B5959479B52A6E5B123D9AB9E5AD7A112D7A8DD1AD3F164A3A4832051DA6BD16B59FE21BAEB490862C32EA05A5919D2EDE37AD7D",
    );
    let mut sig = bytes::<132>(
        "01A1E4DB6967154C560429B2985F98BBBC2A3EA3BAE8820EF2A55B3C6502667E3F698C6B48F5A889347302B860E9F6AA7DD068100AC518DEDADFC3D020096E5C291300D6E7342F7A147D420B4D714E9B1B142A9C5DD3CEDAB98FE3D2D2C2AFC73FAA61A347B898A8D9A31FDF454E708CBD313EF4A3A7EC165CE6FDB46C21AC84132F7F27",
    );
    let cached = PublicKey::parse(&verifier, &mut work, &pk).unwrap();
    assert_eq!(cached.as_bytes(), &pk);
    assert!(cached.verify(&verifier, &mut work, &[0; 32], &sig));
    assert!(!cached.verify(&verifier, &mut work, &[1; 32], &sig));
    assert!(!cached.verify(&verifier, &mut work, &[0; 32], &sig[..131]));

    let good = Item {
        public: &pk,
        message: &[0; 32],
        signature: &sig,
    };
    let mut items = [good; 25];
    let mut results = [false; 25];
    for count in 0..=25 {
        let ok = verify_many(&verifier, &mut work, &items[..count], &mut results[..count]);
        assert_eq!(ok, count != 0);
        assert!(results[..count].iter().all(|&r| r));
    }
    assert!(!verify_many(
        &verifier,
        &mut work,
        &items[..24],
        &mut results
    ));
    assert_eq!(results, [false; 25]);
    // One bad encoding, one false equation, one out-of-field x, and a
    // truncated tail. Neighbours must keep their own verdicts.
    let mut invalid = [255; 66];
    invalid[0] = 1;
    items[1].public = &pk[..65];
    items[10].message = b"changed";
    items[16].public = &invalid;
    items[24].signature = &sig[..131];
    results.fill(true);
    assert!(!verify_many(&verifier, &mut work, &items, &mut results));
    for (i, &valid) in results.iter().enumerate() {
        assert_eq!(valid, !matches!(i, 1 | 10 | 16 | 24));
    }

    let mut check = |p: &[u8], s: &[u8]| verify(&verifier, &mut work, p, &[0; 32], s);
    assert!(check(&pk, &sig));
    assert!(!check(&pk[..65], &sig));
    assert!(!check(&pk, &sig[..131]));
    for mask in [0x80, 0x02] {
        pk[0] ^= mask;
        assert!(!check(&pk, &sig));
        pk[0] ^= mask;
        sig[0] ^= mask;
        assert!(!check(&pk, &sig));
        sig[0] ^= mask;
    }
    sig[66..].fill(0xff);
    assert!(!check(&pk, &sig));
}

// The public rows of Roasbeef/libp521 e364d0e, testdata/packed66/hd.txt.
#[test]
fn public_wallet_path() {
    let mut work = Work::new();
    let mut storage = vec![0; CURVE_WORDS];
    let mut extra = vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let verifier = curve.extend(&mut extra, &mut work).unwrap();

    let rows: Vec<_> = include_str!("hd-public.txt")
        .lines()
        .map(|line| line.split_once(' ').unwrap().1)
        .collect();
    assert_eq!(rows.len(), 8);
    let raw: Vec<_> = rows
        .as_chunks::<2>()
        .0
        .iter()
        .map(|r| bytes::<146>(r[1]))
        .collect();
    let nodes: Vec<_> = raw
        .iter()
        .map(|b| PublicNode::parse(&verifier, &mut work, b).unwrap())
        .collect();
    for (i, node) in nodes.iter().enumerate() {
        assert_eq!(node.depth(), i as u8);
        assert_eq!(node.key().identifier(), bytes::<32>(rows[i * 2]));
        assert_eq!(node.as_bytes(), &raw[i]);
    }
    assert!(!nodes[0].verify_child(&verifier, &mut work, 0x8000_0007, &nodes[1]));
    assert!(
        nodes[0]
            .derive_child(&verifier, &mut work, 0x8000_0007)
            .is_none()
    );
    let child = nodes[1].derive_child(&verifier, &mut work, 42).unwrap();
    assert_eq!(child, raw[2]);
    let next = PublicNode::parse(&verifier, &mut work, &child).unwrap();
    assert_eq!(next.derive_child(&verifier, &mut work, 17), Some(raw[3]));
    let mut deep = raw[1];
    deep[7] = 255;
    let last = PublicNode::parse(&verifier, &mut work, &deep).unwrap();
    assert!(last.derive_child(&verifier, &mut work, 0).is_none());
    assert!(nodes[1].verify_child(&verifier, &mut work, 42, &nodes[2]));
    assert!(nodes[2].verify_child(&verifier, &mut work, 17, &nodes[3]));
    assert!(!nodes[2].verify_child(&verifier, &mut work, 18, &nodes[3]));
    assert!(!nodes[0].verify_child(&verifier, &mut work, 42, &nodes[2]));
    for offset in [0, 4, 5, 6, 8, 15, 80] {
        let mut invalid = raw[0];
        invalid[offset] ^= if offset == 80 { 2 } else { 1 };
        assert!(PublicNode::parse(&verifier, &mut work, &invalid).is_none());
    }
    assert!(PublicNode::parse(&verifier, &mut work, &raw[1][..145]).is_none());
    for offset in [7, 8, 15, 16, 79, 80] {
        let mut changed = raw[2];
        changed[offset] ^= if offset == 80 { 128 } else { 1 };
        let other = PublicNode::parse(&verifier, &mut work, &changed).unwrap();
        assert!(!nodes[1].verify_child(&verifier, &mut work, 42, &other));
    }
    let mut substitute = raw[2];
    substitute[80..].copy_from_slice(&raw[0][80..]);
    let other = PublicNode::parse(&verifier, &mut work, &substitute).unwrap();
    assert!(!nodes[1].verify_child(&verifier, &mut work, 42, &other));
}

#[test]
fn public_tweak_exceptions() {
    use fastp::{Point, Secret};
    let mut work = Work::new();
    let mut storage = vec![0; CURVE_WORDS];
    let mut extra = vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let verifier = curve.extend(&mut extra, &mut work).unwrap();
    let mut one = [0; 66];
    one[65] = 1;
    let mut two = one;
    two[65] = 2;
    let g = curve.public_key(&mut work, &Secret(one)).unwrap();
    let twice = curve.public_key(&mut work, &Secret(two)).unwrap();
    let order = bytes::<66>(concat!(
        "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "fa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409"
    ));
    let mut negative_one = order;
    negative_one[65] -= 1;
    let mut add = |p, t| verifier.add_public_tweak(&mut work, &p, &t);
    assert_eq!(add(g, [0; 66]), Ok(g));
    assert_eq!(add(g, one), Ok(twice));
    assert!(add(g, negative_one).is_err());
    assert!(add(g, order).is_err());
    assert!(add(Point([[0; 66]; 2]), one).is_err());
    assert_eq!(add(twice, negative_one), Ok(g));
}
