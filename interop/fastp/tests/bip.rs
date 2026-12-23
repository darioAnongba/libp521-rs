// Vector 0 from Brandon Black's P-521 Schnorr draft (BSD-2-Clause).
// https://github.com/bitcoin-hashstone/bips/blob/621d3bb8e3ccf8643a1313177a997361cb538d52/bip-p521-schnorr/test-vectors.csv
use hashstone_fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, P521, Work, verify};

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
