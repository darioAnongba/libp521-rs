// Public-input driver for bip-p521-schnorr/differential.py. The library
// itself stays no_std. One line per key, message ("-" if empty) and signature.
use hashstone_fastp::{
    CURVE_WORDS, Cpu, EXTRA_WORDS, Item, P521, PublicKey, Work, verify, verify_many,
};
use std::io::{self, BufRead};

fn hex(s: &str) -> Vec<u8> {
    assert!(s.is_ascii() && s.len().is_multiple_of(2));
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

type Row = (Vec<u8>, Vec<u8>, Vec<u8>);

fn check(curve: &hashstone_fastp::Extra<'_, 66>, work: &mut Work, rows: &[Row]) {
    let items: Vec<_> = rows
        .iter()
        .map(|(public, message, signature)| Item {
            public,
            message,
            signature,
        })
        .collect();
    let mut results = vec![false; rows.len()];
    let all = verify_many(curve, work, &items, &mut results);
    assert_eq!(all, results.iter().all(|&ok| ok));
    for (item, ok) in items.iter().zip(results) {
        assert_eq!(
            ok,
            verify(curve, work, item.public, item.message, item.signature)
        );
        let cached = PublicKey::parse(curve, work, item.public);
        assert_eq!(
            ok,
            cached.is_some_and(|key| key.verify(curve, work, item.message, item.signature))
        );
        println!("{}", u8::from(ok));
    }
}

fn main() {
    let mut work = Work::new();
    let mut storage = vec![0; CURVE_WORDS];
    let mut extra = vec![0; EXTRA_WORDS];
    let curve = P521::new(&mut storage, &mut work, Cpu::detect()).unwrap();
    let verifier = curve.extend(&mut extra, &mut work).unwrap();
    let mut rows = Vec::with_capacity(17);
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
        rows.push((pk, msg, sig));
        if rows.len() == 17 {
            check(&verifier, &mut work, &rows);
            rows.clear();
        }
    }
    if !rows.is_empty() {
        check(&verifier, &mut work, &rows);
    }
}
