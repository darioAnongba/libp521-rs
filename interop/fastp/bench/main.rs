// Standalone comparison driver. Only the baseline and test data use p521-bitcoin.
use hashstone_fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, P521, Work, verify};
use p521_bitcoin::v4::{PublicKey, SigningKey, batch};
use std::{hint::black_box, io::BufRead, time::Instant};

mod private;
mod protocols;
mod stages;

unsafe extern "C" {
    fn secp256k1_selftest();
    fn secp521r1_selftest();
    fn create_bip340(sk: *const u8, msg: *const u8, pk: *mut u8, sig: *mut u8) -> i32;
    fn verify_bip340(pk: *const u8, msg: *const u8, sig: *const u8) -> i32;
    fn verify_p521(pk: *const u8, msg: *const u8, sig: *const u8) -> i32;
}

struct Case {
    msg: [u8; 32],
    k1: [u8; 32],
    bip340: [u8; 64],
    pk: [u8; 66],
    sig: [u8; 132],
}

impl Case {
    fn generate(i: usize) -> Self {
        // Same deterministic message and secret-key patterns as the C benchmark.
        let bytes = |j: usize| (i * 37 + j * 11 + 1) as u8;
        let msg = std::array::from_fn(|j| (i * 13 + j * 7) as u8);
        let sk: [u8; 32] = std::array::from_fn(bytes);
        let (mut k1, mut bip340) = ([0; 32], [0; 64]);
        // SAFETY: fixed-size input and output arrays, distinct and live for this call.
        assert_eq!(
            unsafe {
                create_bip340(
                    sk.as_ptr(),
                    msg.as_ptr(),
                    k1.as_mut_ptr(),
                    bip340.as_mut_ptr(),
                )
            },
            1
        );
        let mut secret = std::array::from_fn(bytes);
        secret[0] = 0;
        let key = SigningKey::from_bytes(&secret).unwrap();
        let pk = key.public_key().to_bytes();
        let sig = key
            .sign(&msg, &std::array::from_fn(|j| (i + j) as u8))
            .unwrap();
        Self {
            msg,
            k1,
            bip340,
            pk,
            sig,
        }
    }

    fn k1(&self) -> bool {
        // SAFETY: C reads a 32-byte key, 32-byte message and 64-byte signature.
        unsafe { verify_bip340(self.k1.as_ptr(), self.msg.as_ptr(), self.bip340.as_ptr()) == 1 }
    }

    fn c521(&self) -> bool {
        // SAFETY: C reads a 66-byte key, 32-byte message and 132-byte signature.
        unsafe { verify_p521(self.pk.as_ptr(), self.msg.as_ptr(), self.sig.as_ptr()) == 1 }
    }

    fn rust521(&self) -> bool {
        PublicKey::from_bytes(&self.pk)
            .and_then(|pk| pk.verify(&self.msg, &self.sig))
            .is_ok()
    }
}

fn decode(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    s.as_bytes()
        .chunks_exact(2)
        .map(|hex| u8::from_str_radix(std::str::from_utf8(hex).unwrap(), 16).unwrap())
        .collect()
}

fn time(cases: &[Case], mut f: impl FnMut(&Case) -> bool) -> f64 {
    const PASSES: usize = 8;
    let start = Instant::now();
    for _ in 0..PASSES {
        for case in cases {
            assert!(black_box(f(black_box(case))));
        }
    }
    start.elapsed().as_secs_f64() * 1e9 / (cases.len() * PASSES) as f64
}

fn pair<A, B>(
    count: usize,
    round: usize,
    mut old: impl FnMut(usize) -> A,
    mut new: impl FnMut(usize) -> B,
) -> [f64; 2] {
    fn time<T>(count: usize, f: &mut impl FnMut(usize) -> T) -> f64 {
        let start = Instant::now();
        for i in 0..count {
            black_box(f(black_box(i)));
        }
        start.elapsed().as_secs_f64() * 1e9 / count as f64
    }
    if round.is_multiple_of(2) {
        [time(count, &mut old), time(count, &mut new)]
    } else {
        let fast = time(count, &mut new);
        [time(count, &mut old), fast]
    }
}

fn check_wallet(verifier: &hashstone_fastp::Extra<'_, 66>, work: &mut Work) {
    use hashstone_fastp::PublicNode;
    use p521_bitcoin::v4::hd::Node;
    for seed in 0..4 {
        let account = Node::master(&[seed; 32])
            .unwrap()
            .child(0x8000_0007)
            .unwrap();
        let parent = account.neuter();
        let encoded = parent.to_public();
        let node = PublicNode::parse(verifier, work, &encoded).unwrap();
        for index in [0, 1, 17, 42, 255, 65536, 0x1234_5678, 0x7fff_ffff] {
            let raw = parent.child(index).unwrap().to_public();
            assert_eq!(node.derive_child(verifier, work, index), Some(raw));
            let child = PublicNode::parse(verifier, work, &raw).unwrap();
            assert!(node.verify_child(verifier, work, index, &child));
            assert!(!node.verify_child(verifier, work, index ^ 1, &child));
            let key = account.child(index).unwrap();
            let msg = index.to_be_bytes();
            let sig = key.extended().key.sign(&msg, &[seed; 32]).unwrap();
            assert!(child.key().verify(verifier, work, &msg, &sig));
            assert!(!node.key().verify(verifier, work, &msg, &sig));
        }
    }
    eprintln!("32 public HD children and associated signatures matched the v4 wallet");
}

// Both implementations start with a parsed parent, derive the same 100
// siblings and return the entire public envelope, including its origin.
fn children(curve: &hashstone_fastp::Extra<'_, 66>, work: &mut Work) {
    use hashstone_fastp::PublicNode;
    use p521_bitcoin::v4::hd::Node;
    let parent = Node::master(&[42; 32])
        .unwrap()
        .child(0x8000_0007)
        .unwrap()
        .neuter();
    let raw = parent.to_public();
    let watch = PublicNode::parse(curve, work, &raw).unwrap();
    let baseline = |i| parent.child(i).unwrap().to_public();
    let mut fast = |i| watch.derive_child(curve, work, i).unwrap();
    for i in 0..100 {
        assert_eq!(baseline(i), fast(i));
    }
    fn measure(mut child: impl FnMut(u32) -> [u8; 146]) -> f64 {
        let start = Instant::now();
        for i in 0..100 {
            black_box(child(black_box(i)));
        }
        start.elapsed().as_secs_f64() * 1e9 / 100.
    }
    println!("round,rust_child_ns,fastp_child_ns");
    for round in 0..18 {
        let (old, new) = if round % 2 == 0 {
            (measure(baseline), measure(&mut fast))
        } else {
            let new = measure(&mut fast);
            (measure(baseline), new)
        };
        if round >= 2 {
            println!("{},{old:.2},{new:.2}", round - 1);
        }
    }
}

fn main() {
    // SAFETY: initialization of both statically linked C libraries, no arguments.
    unsafe {
        secp256k1_selftest();
        secp521r1_selftest()
    }
    let cpu = Cpu::detect();
    eprintln!("fastp CPU flags {:#x}", cpu.bits());
    let mut work = Work::new();
    let mut storage = vec![0; CURVE_WORDS];
    let mut ext = vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, cpu).unwrap();
    let verifier = curve.extend(&mut ext, &mut work).unwrap();

    check_wallet(&verifier, &mut work);
    assert!(batch::verify(&[]).is_err());
    let mut published = Vec::new();
    let mut count = 0;
    let mut signing = 0;
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split(',').collect();
        let (pk, message, sig) = (decode(fields[0]), decode(fields[1]), decode(fields[2]));
        let expected = match fields[3] {
            "TRUE" => true,
            "FALSE" => false,
            _ => panic!("missing verification result"),
        };
        if !fields[4].is_empty() {
            let key = hashstone_fastp::SigningKey::from_bytes(&decode(fields[4])).unwrap();
            let aux = decode(fields[5]).try_into().unwrap();
            assert_eq!(key.public_key(&verifier, &mut work).unwrap().as_slice(), pk);
            assert_eq!(
                key.sign(&verifier, &mut work, &message, &aux)
                    .unwrap()
                    .as_slice(),
                sig
            );
            signing += 1;
        }
        let ok = verify(&verifier, &mut work, &pk, &message, &sig);
        assert_eq!(ok, expected, "fastp vector {count}");

        // The wallet batch API takes parsed keys and fixed-width signatures.
        // Ill-formed wire inputs fail before the API can be called.
        if let (Ok(bytes), Ok(signature)) = (pk.as_slice().try_into(), sig.as_slice().try_into())
            && let Ok(key) = PublicKey::from_bytes(bytes)
        {
            let item = batch::Item {
                key,
                message: &message,
                signature,
            };
            assert_eq!(
                key.verify(&message, signature).is_ok(),
                expected,
                "wallet vector {count}"
            );
            assert_eq!(
                batch::verify(&[item]).is_ok(),
                expected,
                "singleton vector {count}"
            );
        } else {
            assert!(!expected, "unexpected decoding error in vector {count}");
        }
        let cached = hashstone_fastp::PublicKey::parse(&verifier, &mut work, &pk);
        assert_eq!(
            cached.is_some_and(|key| key.verify(&verifier, &mut work, &message, &sig)),
            expected
        );
        published.push((pk, message, sig, expected));
        count += 1;
    }
    assert_eq!(count, 23);
    assert_eq!(signing, 5);
    let inputs: Vec<_> = published
        .iter()
        .map(|(public, message, signature, _)| hashstone_fastp::Item {
            public,
            message,
            signature,
        })
        .collect();
    let mut results = [true; 23];
    assert!(!hashstone_fastp::verify_many(
        &verifier,
        &mut work,
        &inputs,
        &mut results
    ));
    assert!(results.iter().zip(&published).all(|(ok, row)| *ok == row.3));
    let test_only = std::env::args().any(|a| a == "--test");
    if test_only || std::env::args().any(|a| a == "--protocols") {
        protocols::run(&verifier, &mut work, test_only);
        if !test_only {
            return;
        }
    }
    if test_only || std::env::args().any(|a| a == "--private") {
        private::run(&verifier, &mut work, test_only);
        if !test_only {
            return;
        }
    }
    let mut fast = |c: &Case| verify(&verifier, &mut work, &c.pk, &c.msg, &c.sig);
    let mut cases: Vec<_> = (0..64).map(Case::generate).collect();
    for c in &mut cases {
        assert!(c.k1() && c.c521() && c.rust521() && fast(c));
        c.msg[0] ^= 1;
        assert!(!c.k1() && !c.c521() && !c.rust521() && !fast(c));
        c.msg[0] ^= 1;
    }
    eprintln!("23 draft vectors, 64 synthetic cases and 64 changed messages passed");
    if std::env::args().any(|a| a == "--children") {
        return children(&verifier, &mut work);
    }
    if test_only || std::env::args().any(|a| a == "--stages") {
        return stages::run(&verifier, &mut work, &mut cases, test_only);
    }
    // Rotate which implementation goes first. Exclude two warm-up rounds.
    println!("round,bip340_ns,core_p521_ns,rust_v4_ns,fastp_v4_ns");
    for round in 0..18 {
        let mut ns = [0.; 4];
        for j in 0..4 {
            let i = (round + j) % 4;
            ns[i] = match i {
                0 => time(&cases, Case::k1),
                1 => time(&cases, Case::c521),
                2 => time(&cases, Case::rust521),
                _ => time(&cases, &mut fast),
            };
        }
        if round >= 2 {
            println!(
                "{},{:.2},{:.2},{:.2},{:.2}",
                round - 1,
                ns[0],
                ns[1],
                ns[2],
                ns[3]
            );
        }
    }
}
