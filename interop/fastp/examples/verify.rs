// Public-input driver for bip-p521-schnorr/differential.py. The library
// itself stays no_std. One line per key, message ("-" if empty) and signature.
use hashstone_fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, P521, Work, verify};
use std::io::{self, BufRead};

fn hex(s: &str) -> Vec<u8> {
    assert!(s.is_ascii() && s.len().is_multiple_of(2));
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn main() {
    let mut work = Work::new();
    let mut storage = vec![0; CURVE_WORDS];
    let mut extra = vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let verifier = curve.extend(&mut extra, &mut work).unwrap();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split_ascii_whitespace();
        let pk = hex(parts.next().unwrap());
        let msg = match parts.next().unwrap() {
            "-" => Vec::new(),
            data => hex(data),
        };
        let sig = hex(parts.next().unwrap());
        assert!(parts.next().is_none());
        println!(
            "{}",
            u8::from(verify(&verifier, &mut work, &pk, &msg, &sig))
        );
    }
}
