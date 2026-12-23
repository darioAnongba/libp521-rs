// Standalone comparison driver. Only the baseline and test data use p521-bitcoin.
use hashstone_fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, P521, Work, verify};
use p521_bitcoin::v4::{PublicKey, SigningKey, batch};
use std::{hint::black_box, io::BufRead, time::Instant};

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

    assert!(batch::verify(&[]).is_err());
    let mut count = 0;
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split(',').collect();
        let (pk, message, sig) = (decode(fields[0]), decode(fields[1]), decode(fields[2]));
        let expected = match fields[3] {
            "TRUE" => true,
            "FALSE" => false,
            _ => panic!("missing verification result"),
        };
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
        count += 1;
    }
    assert_eq!(count, 23);
    let mut fast = |c: &Case| verify(&verifier, &mut work, &c.pk, &c.msg, &c.sig);
    let mut cases: Vec<_> = (0..64).map(Case::generate).collect();
    for c in &mut cases {
        assert!(c.k1() && c.c521() && c.rust521() && fast(c));
        c.msg[0] ^= 1;
        assert!(!c.k1() && !c.c521() && !c.rust521() && !fast(c));
        c.msg[0] ^= 1;
    }
    eprintln!("23 draft vectors, 64 synthetic cases and 64 changed messages passed");
    let test_only = std::env::args().any(|a| a == "--test");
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
