// Measure the public operations separately on the same synthetic signatures.
// Isolated stages start from prepared inputs. The three end-to-end paths
// start from the actual wire bytes, without precomputed keys or challenges.
use super::Case;
use fastp::{Claim, Extra, Point, Work};
use std::hint::black_box;
use std::time::Instant;

#[path = "../src/transcript.rs"]
mod transcript;

fn sec(p: &[u8]) -> [u8; 67] {
    let mut out = [0; 67];
    out[0] = 2 | (p[0] >> 7);
    out[1..].copy_from_slice(p);
    out[1] &= 1;
    out
}

fn hash(c: &Case) -> [u8; 66] {
    transcript::challenge(&c.sig[..66], &c.pk, &c.msg)
}

// Benchmark only. Share one decompression call across eight signatures,
// then check eight distinct equations. No probabilistic batch verification.
fn eight(curve: &Extra<'_, 66>, work: &mut Work, cases: &[Case]) -> bool {
    assert_eq!(cases.len(), 8);
    let mut pairs = [[[0; 67]; 2]; 8];
    for (dst, c) in pairs.iter_mut().zip(cases) {
        if (c.pk[0] | c.sig[0]) & 0x7e != 0 {
            return false;
        }
        *dst = [sec(&c.pk), sec(&c.sig[..66])];
    }
    let mut points = [Point([[0; 66]; 2]); 16];
    if curve
        .decompress(work, &mut points, pairs.as_flattened().as_flattened())
        .is_err()
    {
        return false;
    }
    points.chunks_exact(2).zip(cases).all(|(p, c)| {
        let claim = Claim {
            key: p[0],
            r: p[1],
            h: hash(c),
            s: c.sig[66..].try_into().unwrap(),
        };
        curve.check_claim(work, &claim).is_ok()
    })
}

fn per_signature<T>(items: &[T], group: usize, passes: usize, mut op: impl FnMut(&[T])) -> f64 {
    assert!(items.len().is_multiple_of(group));
    let start = Instant::now();
    for _ in 0..passes {
        for chunk in items.chunks_exact(group) {
            op(black_box(chunk));
        }
    }
    start.elapsed().as_secs_f64() * 1e9 / (passes * items.len()) as f64
}

pub(super) fn run(curve: &Extra<'_, 66>, work: &mut Work, cases: &mut [Case], test_only: bool) {
    for group in cases.chunks_exact_mut(8) {
        assert!(eight(curve, work, group));
        for i in 0..8 {
            group[i].msg[0] ^= 1;
            assert!(!eight(curve, work, group));
            group[i].msg[0] ^= 1;
            group[i].pk[0] ^= 2;
            assert!(!eight(curve, work, group));
            group[i].pk[0] ^= 2;
            group[i].sig[0] ^= 2;
            assert!(!eight(curve, work, group));
            group[i].sig[0] ^= 2;
        }
    }
    if test_only {
        return;
    }
    let pairs: Vec<_> = cases
        .iter()
        .map(|c| [sec(&c.pk), sec(&c.sig[..66])])
        .collect();
    let mut points = [Point([[0; 66]; 2]); 16];
    let mut claims = Vec::new();
    for (group, items) in pairs.chunks_exact(8).zip(cases.chunks_exact(8)) {
        curve
            .decompress(work, &mut points, group.as_flattened().as_flattened())
            .unwrap();
        for (p, c) in points.chunks_exact(2).zip(items) {
            let claim = Claim {
                key: p[0],
                r: p[1],
                h: hash(c),
                s: c.sig[66..].try_into().unwrap(),
            };
            curve.check_claim(work, &claim).unwrap();
            claims.push(claim);
        }
    }
    println!(
        "round,decompress_pair_ns,decompress_eight_pairs_ns,challenge_ns,check_claim_ns,bip340_ns,single_ns,eight_ns"
    );
    for round in 0..23 {
        let mut ns = [0.; 7];
        for j in 0..7 {
            let i = (round + j) % 7;
            ns[i] = match i {
                0 | 1 => per_signature(&pairs, if i == 0 { 1 } else { 8 }, 24, |group| {
                    let out = &mut points[..2 * group.len()];
                    curve
                        .decompress(work, out, group.as_flattened().as_flattened())
                        .unwrap();
                    black_box(out);
                }),
                2 => per_signature(cases, 1, 128, |c| {
                    black_box(hash(&c[0]));
                }),
                3 => per_signature(&claims, 1, 8, |c| curve.check_claim(work, &c[0]).unwrap()),
                4 => super::time(cases, Case::k1),
                5 => super::time(cases, |c| {
                    hashstone_fastp::verify(curve, work, &c.pk, &c.msg, &c.sig)
                }),
                _ => per_signature(cases, 8, 8, |cs| assert!(black_box(eight(curve, work, cs)))),
            };
        }
        if round >= 2 {
            print!("{}", round - 1);
            for value in ns {
                print!(",{value:.2}");
            }
            println!();
        }
    }
}
