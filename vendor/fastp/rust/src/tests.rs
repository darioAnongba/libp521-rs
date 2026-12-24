//! The programs and tables against those of the C (this needs build/programs: make check-rust), the choice of machines,
//! refusals, and the portable arithmetic. checks.rs has the rest.
extern crate std;
use super::*;
use std::{boxed::Box, cell::RefCell, format, process::Command, string::*, thread_local, vec};

thread_local!(static RECORD: RefCell<(bool, String, u64)> = RefCell::default());

/// Records the program, and the pace and the numbers that it finds.
pub fn record(p: &[u64], m: &Memory) {
    if !RECORD.with_borrow(|r| r.0) {
        return;
    }
    let (mut length, mut data) = (0, false);
    while data || p[length] & 255 != END {
        data = !data && (p[length] & 255 == SCAN || p[length] & 255 == CHORD || p[length] & 255 == CHORDBY);
        length += 1;
    }
    record_hash(&p[..length + 1]);
    let seen = RECORD.with_borrow(|r| r.2); // of PACE; compares.rs follows programs alone
    if seen != 0 {
        record_hash(&[&[m.0[PACE] & seen], &m.0[SLOT * T1..SLOT * WORK]].concat())
    }
}

fn record_hash(words: &[u64]) {
    let hash = words.iter().fold(0u64, |hash, word| (hash ^ word).wrapping_mul(0x100000001b3).wrapping_add(1));
    RECORD.with_borrow_mut(|r| r.1 += &format!("{hash:016x}\n"))
}

fn operations<const L: usize>(cpu: Cpu, method: usize) -> Result<(), Error> {
    let w = &mut Work::new();
    RECORD.with_borrow_mut(|r| r.0 = false);
    let (c, d) = (Curve::<L>::with(vec![0; CURVE_WORDS].leak(), w, cpu, method)?, Secret([1; L]));
    RECORD.with_borrow_mut(|r| (r.0, r.2) = (true, !0));
    let q = c.public_key(w, &d)?;
    c.ecdh(w, &mut Secret::zero(), &d, &q, &Secret([1; 32]))?;
    let rs = c.sign(w, &d, &d, &[1; 64])?;
    c.verify(w, &q, &[1; 64], &rs)?;
    let key = c.prepare_key(w, vec![0; KEY_WORDS], &q)?;
    let peer = c.prepare_peer(w, vec![0; PEER_WORDS], &q, &Secret([1; 32]))?;
    c.ecdh_prepared(w, &mut Secret::zero(), &d, &peer)?;
    c.verify_prepared(w, &key, &[1; 64], &rs)?;
    further(&c, w, &q, &rs)?;
    let [public, secret] = [PUBLIC, SECRET].map(|i| c.c.shapes[i].at[c.c.shapes[i].count + 1]);
    let (key, peer) = (c.tables(&key.0, KEY_WORDS)?, c.tables(&peer.0, PEER_WORDS)?);
    [&c.c.constants, c.programs, &c.public[..public], &c.secret[..secret], &key[..public], &peer[..secret]]
        .into_iter()
        .for_each(record_hash);
    Ok(())
}

/// The claim s = r + a for h = 1, with small numbers.
fn small_claim<const L: usize>(c: &Curve<L>, w: &mut Work, i: u8) -> public::Claim<L> {
    let number = |high: u8, low: u8| {
        core::array::from_fn(|j| {
            if j == L - 1 {
                low
            } else if j == L - 2 {
                high
            } else {
                0
            }
        })
    };
    let [key, r] = [0, 7 + i].map(|high| c.public_key(w, &Secret(number(high, 101 + i))).unwrap());
    public::Claim { key, r, s: number(7 + i, 202 + 2 * i), h: number(0, 1) }
}

fn further<const L: usize>(c: &Curve<L>, w: &mut Work, q: &Point<L>, rs: &Signature<L>) -> Result<(), Error> {
    use public::*;
    let (mut words, eight, mut points) = (vec![0; EXTRA_WORDS], Secrets([[1; L]; 8]), [*q; 9]);
    let e = c.extend(&mut words, w)?;
    e.multiply(w, &mut Secrets([[0; L]; 2]), &Secret([1; L]), q, &Secret([1; 32]))?;
    c.check_point(w, q)?;
    e.public_keys8(w, &mut [[[0; L]; 2]; 8], &eight)?;
    e.sign8(w, &mut [[[0; L]; 2]; 8], &eight, &eight, &[1; 8 * 64])?;
    e.verify_even(w, q, &[1; 64], rs)?;
    for count in [2, 3, 6] {
        e.multiples(w, &mut points[..count], q)?;
        e.verify_multiples(w, &points[..count], &[1; 64], rs)?;
    }
    let claims: [_; 9] = core::array::from_fn(|i| small_claim(c, w, i as u8));
    let compressed: vec::Vec<u8> = claims.iter().flat_map(|x| [&[2], &x.key.0[0][..]].concat()).collect();
    let weights: [[u8; 16]; 9] = core::array::from_fn(|i| core::array::from_fn(|j| (37 * (16 * i + j) + 5) as u8));
    e.decompress(w, &mut points, &compressed)?;
    e.check_claim(w, &claims[0])?;
    e.check_claims(w, &mut vec![0; ROOM_WORDS], &claims, &weights)?;
    RECORD.with_borrow_mut(|r| r.2 = !COLD); // the complete path of a claim asks for code again, unlike in C
    if c.c.method == METHOD {
        batches(c, &e, w);
    }
    RECORD.with_borrow_mut(|r| r.2 = !0);
    record_hash(&words);
    Ok(())
}

/// As in tests/programs.c.
fn batches<const L: usize>(c: &Curve<L>, e: &public::Extra<L>, w: &mut Work) {
    let say = |ok: bool, end: &str| RECORD.with_borrow_mut(|r| r.1 += &format!("{}{end}", ok as u8));
    let weights: vec::Vec<[u8; 16]> =
        (0..170).map(|i| core::array::from_fn(|j| ((16 * i + j) * (16 * i + j) / 7 + 11 * (16 * i + j)) as u8)).collect();
    let (room, mut claims) = (&mut vec![0; public::ROOM_WORDS], vec![]);
    for (j, count) in [1, 2, 7, 8, 21, 29, 84, 83, 170].into_iter().enumerate() {
        let keys = if j % 2 == 1 { count } else { 1 + count / 3 };
        claims.clear();
        for i in 0..count {
            let [mut a, mut r, mut h] = [[0; L]; 3];
            (a[9], a[L - 1], r[20], r[L - 1], h[L - 1]) = ((3 + i % keys) as u8, 5, (7 + i) as u8, (i / 2) as u8, 1);
            let [key, point] = [a, r].map(|k| c.public_key(w, &Secret(k)).unwrap());
            claims.push(public::Claim { key, r: point, s: core::array::from_fn(|k| a[k] + r[k]), h });
        }
        say(e.check_claims(w, room, &claims, &weights[..count]).is_ok(), "");
        claims[count - 1].s[L - 1] ^= 1;
        say(e.check_claims(w, room, &claims, &weights[..count]).is_ok(), "");
        claims[count - 1].s[L - 1] ^= 1;
        if count > 2 && count < 30 {
            claims[0] = claims[2];
        }
        say(e.check_claims(w, room, &claims, &weights[..count]).is_ok(), "");
        if count == 7 {
            claims[1].s[L - 1] ^= 1;
            say(e.check_claims(w, room, &claims, &weights[..7]).is_ok(), "");
        }
        say(true, "\n");
    }
    let (mut compressed, mut points) = (vec![], [claims[0].key; 35]);
    for i in 0..35 {
        compressed.extend([&[2 + i as u8 % 2], &claims[i].key.0[0][..]].concat());
        say(e.decompress(w, &mut points[..i + 1], &compressed).is_ok(), "\n");
    }
    for i in 0..7 {
        let (was, m, mut carry) = (claims[8], number(&c.c.constants, SLOT * if i < 4 { P } else { N }), 0);
        let public::Claim { key: Point([a, b]), r: Point([x, y]), s, h } = &mut claims[8];
        let part = [a, b, x, y, s, h].into_iter().nth(i % 6).unwrap();
        for j in 0..L {
            carry = carry / 256 + part[L - 1 - j] as u64 + if i < 6 { m[j / 8] >> (j % 8 * 8) & 255 } else { (j == 0) as u64 };
            part[L - 1 - j] = carry as u8;
        }
        assert!(e.check_claims(w, room, &claims[..9], &weights[..9]).is_err());
        say(false, "");
        assert!(e.check_claim(w, &claims[8]).is_err());
        say(false, "\n");
        claims[8] = was;
        c.check_point(w, &claims[0].key).unwrap(); // refusals leave other numbers behind
    }
    for i in (1..L - 1).step_by(3) {
        let [mut a, mut r, mut h] = [[0; L]; 3];
        (a[L - 2], r[2], r[L - 1], h[L - 1], h[L - 1 - i]) = (1, 9, i as u8, 3, 1);
        let ([key, point], mut s) = ([a, r].map(|k| c.public_key(w, &Secret(k)).unwrap()), r);
        s[L - 2] += 3;
        s[L - 2 - i] += 1;
        say(e.check_claim(w, &public::Claim { key, r: point, s, h }).is_ok(), "\n");
    }
    let claim = &mut claims[9];
    (claim.h[L - 1], claim.s[9], claim.s[L - 1]) = (0, 0, claim.s[L - 1] - 5);
    say(e.check_claim(w, claim).is_ok(), "\n");
    claim.r = claim.key;
    say(e.check_claim(w, claim).is_ok(), "\n");
    claim.s = [0; L];
    say(e.check_claim(w, claim).is_ok(), "\n");
    (claim.s[9], claim.s[L - 1], claim.h[L - 1]) = (12, 5, 1);
    say(e.check_claim(w, claim).is_ok(), "\n");
    for i in 2..10 {
        let [d, k] = [i, 1].map(|x| Secret(core::array::from_fn(|j| [0, x, i, 0][j.min(3)])));
        let (q, rs) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &k, &d.0[..40]).unwrap());
        say(e.verify_even(w, &q, &d.0[..40], &rs).is_ok(), "\n");
        let (rs, mut off) = (c.sign(w, &d, &d, &[]).unwrap(), q);
        say(c.verify(w, &q, &[], &rs).is_ok(), "\n");
        off.0[1][9] ^= 1;
        say(c.verify(w, &off, &[], &rs).is_ok(), "\n");
    }
}

/// Off the curve, multiply checks the point, clears, and runs nothing on the key.
#[test]
fn multiply_stops() {
    let w = &mut Work::new();
    let c = P384::new(vec![0; CURVE_WORDS].leak(), w, Cpu::detect()).unwrap();
    let e = c.extend(vec![0; public::EXTRA_WORDS].leak(), w).unwrap();
    RECORD.with_borrow_mut(|r| r.0 = true);
    assert!(e.multiply(w, &mut public::Secrets([[0; 48]; 2]), &Secret([1; 48]), &Point([[1; 48]; 2]), &Secret([7; 32])).is_err());
    assert_eq!(RECORD.take().1.lines().count(), 2);
}

/// Each condition on a short pair counts.
#[test]
fn short_pairs() {
    short_pairs_of::<48>();
    short_pairs_of::<66>();
}

fn short_pairs_of<const L: usize>() {
    let c = Curve::<L>::new(vec![0; CURVE_WORDS].leak(), &mut Work::new(), Cpu(0)).unwrap();
    let (small, n) = (|x: u64| [x, 0, 0, 0, 0, 0, 0, 0, 0], number(&c.c.constants, SLOT * N));
    let (large, less) = (add(&power(192), &small(1)), |x: u64| sub(&small(0), &small(x)).0);
    assert!(c.short_pair(&small(15), &small(3), &small(5), 192).is_some());
    assert!(c.short_pair(&small(15), &less(3), &sub(&n, &small(5)).0, 192).is_some());
    assert!(c.short_pair(&small(15), &less(3), &small(5), 192).is_none());
    assert!(c.short_pair(&small(10), &small(2), &small(5), 192).is_none());
    assert!(c.short_pair(&large, &small(1), &large, 192).is_none());
    assert!(c.short_pair(&small(0), &large, &small(0), 192).is_none());
}

#[test]
#[ignore = "needs build/programs: make check-rust"]
fn programs() {
    let others = (1..=CHAINS.len()).chain((1..6).map(|comb| comb << 8)).filter(|_| METHOD == 0);
    for (cpu, method) in [METHOD].into_iter().chain(others).flat_map(|method| checks::cpus().map(|cpu| (cpu, method))) {
        RECORD.with_borrow_mut(|r| {
            r.1 = format!("{MEMORY} {ONCE_WORDS} {} {} {}\n", CURVE_WORDS - 7, KEY_WORDS - 7, PEER_WORDS - 11)
        });
        operations::<48>(cpu, method).unwrap();
        operations::<66>(cpu, method).unwrap();
        let c = Command::new(std::env::var("FASTP_PROGRAMS").expect("make check-rust"))
            .args([cpu.0.to_string(), "with".into(), (method - METHOD).to_string()])
            .output()
            .expect("make check-rust");
        assert!(c.status.success());
        assert_eq!(RECORD.take().1, String::from_utf8(c.stdout).unwrap(), "{cpu:?} {method}");
    }
}

/// Which machine runs: the masks, the choice, and detection against that of std (make check-rust-cpus has older cores).
#[test]
fn machines() {
    let kept = Cpu::DIT | Cpu::SB | Cpu::AVX512 | Cpu::SPACED;
    let liked = Cpu::AVX2 | Cpu::PACED | Cpu::WIDE | Cpu::PAIRS | Cpu::SPACED | Cpu::SHORT | Cpu::MIXED | Cpu::NARROW;
    for (x, mask) in (0..16384)
        .step_by(if cfg!(miri) { 33 } else { 1 })
        .flat_map(|x| (0..15).flat_map(move |i| [(x, 1 << i), (x, !(1 << i)), (x, 0)]))
    {
        assert_eq!(
            (Cpu(x).only(mask).0, Cpu(x).prefer(mask).0),
            (x & mask | x & kept, x | mask & if x & Cpu::A64 == 0 { liked } else { Cpu::PAIRS })
        );
    }
    let [x86, arm] =
        [cfg!(target_arch = "x86_64"), cfg!(target_arch = "aarch64")].map(|on| on && cfg!(all(feature = "asm", unix)));
    for (cpu, wide) in (0..32768).step_by(if cfg!(miri) { 33 } else { 1 }).flat_map(|cpu| [(cpu, 0), (cpu, 1)]) {
        let has = |bits: u32| cpu & bits == bits;
        let want = match () {
            _ if x86 && has(Cpu::IFMA | Cpu::NARROW) => Some([Kind::Narrow384, Kind::Narrow521][wide]),
            _ if x86 && has(Cpu::IFMA) => Some([Kind::Ifma384, Kind::Ifma521][wide]),
            _ if x86 && has(Cpu::MULX | Cpu::AVX2) => Some([Kind::Avx2384, Kind::Avx2521][wide]),
            _ if x86 && has(Cpu::MULX) => Some([Kind::Mulx384, Kind::Mulx521][wide]),
            _ if arm && has(Cpu::A64 | Cpu::SVE2) => Some([Kind::Sve384, Kind::Sve521][wide]),
            _ if arm && has(Cpu::A64 | Cpu::PAIRS) => Some([Kind::Words384, Kind::Neon521][wide]),
            _ if arm && has(Cpu::A64) => Some([Kind::Neon384, Kind::Neon521][wide]),
            _ => None,
        };
        assert!(Field::choose([384, 521][wide], Cpu(cpu)).kind == want.unwrap_or([Kind::P384, Kind::P521][wide]));
    }
    #[cfg(target_arch = "x86_64")]
    {
        use std::is_x86_feature_detected as has;
        let mulx = has!("bmi1") && has!("avx2") && has!("bmi2") && has!("adx");
        let avx512 = has!("avx512f") && has!("avx512dq") && has!("avx512bw") && has!("avx512vl");
        let ifma = mulx && avx512 && has!("avx512ifma") && has!("avx512vbmi2");
        let bits = [Cpu::MULX, Cpu::IFMA, Cpu::AVX512].map(|bit| Cpu::detect().0 & bit != 0);
        assert_eq!(bits, [mulx, ifma, has!("avx512f")]);
        // The word of an emulated core, as tests/cpu_test.c wants it. C has no preferences without MULX.
        if let Ok(want) = std::env::var("FASTP_CPU") {
            assert_eq!((Cpu::detect().0 * mulx as u32).to_string(), want);
        }
    }
    #[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_vendor = "apple")))]
    assert_eq!(
        Cpu::detect().0 & !(Cpu::TUNED | Cpu::LANES | cfg!(target_vendor = "apple") as u32 * Cpu::WIDE),
        Cpu::A64
            | std::arch::is_aarch64_feature_detected!("dit") as u32 * (Cpu::DIT | Cpu::PAIRS)
            | std::arch::is_aarch64_feature_detected!("sb") as u32 * Cpu::SB
            | std::arch::is_aarch64_feature_detected!("sve2") as u32 * Cpu::SVE2
    );
}

#[test]
fn refusals_and_clearing() {
    let w = &mut Work::new();
    let [c, fast] = [Cpu::detect().only(0), Cpu::detect()].map(|cpu| P521::new(vec![0; CURVE_WORDS].leak(), w, cpu).unwrap());
    let d = Secret([1; 66]);
    let (q, rs) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &d, &[]).unwrap());
    let (key, peer) = (
        c.prepare_key(w, vec![0; KEY_WORDS], &q).unwrap(),
        c.prepare_peer(w, vec![0; PEER_WORDS], &q, &Secret([7; 32])).unwrap(),
    );
    let same = fast.c.field.kind == c.c.field.kind;
    assert!(c.verify_prepared(w, &key, &[], &rs).is_ok() && fast.verify_prepared(w, &key, &[], &rs).is_ok() == same);
    assert!(fast.ecdh_prepared(w, &mut Secret::zero(), &d, &peer).is_ok() == same);
    assert!(
        c.prepare_key(w, [0; 9], &q).is_err()
            && c.prepare_peer(w, [0; 9], &q, &Secret([7; 32])).is_err()
            && P384::new(&mut [0; 9], w, Cpu(0)).is_err()
    );
    let mut words = vec![0; PEER_WORDS];
    assert!(c.prepare_peer(w, &mut words[..], &Point([[1; 66]; 2]), &Secret([7; 32])).is_err() && words.iter().all(|&x| x == 0));
    assert!([0, 66, 131, 133, 198].iter().all(|&n| Point::<66>::try_from(&[0; 198][..n]).is_err()));
    struct Short(vec::Vec<u64>);
    impl AsMut<[u64]> for Short {
        fn as_mut(&mut self) -> &mut [u64] {
            &mut self.0
        }
    }
    impl AsRef<[u64]> for Short {
        fn as_ref(&self) -> &[u64] {
            &self.0[1..]
        }
    }
    let peer = fast.prepare_peer(w, Short(vec![0; PEER_WORDS]), &q, &Secret([7; 32])).unwrap();
    assert!(fast.ecdh_prepared(w, &mut Secret::zero(), &d, &peer).is_err());
    for c in [c, fast] {
        let w = &mut Work::new();
        c.sign(w, &d, &d, &[]).unwrap();
        assert!(w.p.m.0.iter().all(|&x| x == 0));
        let (off, seed, slots) = (Point([q.0[0]; 2]), Secret([7; 32]), |w: &Work| w.p.m.0[..FIELD_AT].iter().all(|&x| x == 0));
        assert!(c.ecdh(w, &mut Secret::zero(), &d, &off, &seed).is_err() && slots(w));
        assert!(c.prepare_peer(w, vec![0; PEER_WORDS], &off, &seed).is_err() && slots(w));
        assert!(c.prepare_peer(w, vec![0; PEER_WORDS], &q, &seed).is_ok() && w.p.m.0.iter().all(|&x| x == 0));
    }
    let mut d = core::mem::ManuallyDrop::new(d);
    #[allow(unsafe_code)]
    unsafe {
        core::mem::ManuallyDrop::drop(&mut d)
    };
    assert_eq!(d.0, [0; 66]);
    let mut eight = core::mem::ManuallyDrop::new(public::Secrets([[1; 66]; 8]));
    #[allow(unsafe_code)]
    unsafe {
        core::mem::ManuallyDrop::drop(&mut eight)
    };
    assert_eq!(eight.0, [[0; 66]; 8]);
}

/// The set of routines for each core that detect knows, and the bits that take it away.
#[test]
#[cfg(all(feature = "asm", unix, not(miri), any(target_arch = "x86_64", target_arch = "aarch64")))]
fn sets() {
    use crate::routines::*;
    let (ifma, sve, neon) = (Cpu::IFMA | Cpu::MULX, Cpu::A64 | Cpu::SVE2 | Cpu::PAIRS, Cpu::A64 | Cpu::PAIRS);
    let x86 = [
        (ifma | Cpu::SPACED, [ICE_LAKE; 2]),
        (ifma | Cpu::SPACED | Cpu::PACED, [SAPPHIRE; 2]),
        (ifma | Cpu::SPACED | Cpu::MIXED, [EMERALD; 2]),
        (ifma | Cpu::SPACED | Cpu::SHORT, [GRANITE; 2]),
        (ifma | Cpu::AVX2, [ZEN4; 2]),
        (ifma | Cpu::AVX2 | Cpu::WIDE, [ZEN5; 2]),
        (ifma | Cpu::NARROW, [PLAIN; 2]),
        (Cpu::MULX, [SKYLAKE; 2]),
        (Cpu::MULX | Cpu::SPACED, [PLAIN; 2]),
        (Cpu::MULX | Cpu::AVX2, [ZEN3; 2]),
        (Cpu::MULX | Cpu::AVX2 | Cpu::PAIRS, [ZEN2; 2]),
        (Cpu::MULX | Cpu::AVX2 | Cpu::SPACED, [PLAIN; 2]),
        (0, [PLAIN; 2]),
    ];
    let arm = [
        (sve, [NEOVERSE_N3; 2]),
        (sve | Cpu::LANES, [NEOVERSE_V2; 2]),
        (neon | Cpu::LANES, [NEOVERSE_V1; 2]),
        (neon, [APPLE_M2; 2]),
        (neon | Cpu::WIDE, [APPLE; 2]),
        (Cpu::A64, [PLAIN; 2]),
        (Cpu::A64 | Cpu::LANES | Cpu::WIDE, [PLAIN; 2]),
        (0, [PLAIN; 2]),
    ];
    for &(cpu, want) in if cfg!(target_arch = "x86_64") { &x86[..] } else { &arm[..] } {
        assert_eq!([384, 521].map(|bits| Field::choose(bits, Cpu(cpu | Cpu::TUNED)).set), want, "{cpu}");
        assert_eq!([384, 521].map(|bits| Field::choose(bits, Cpu(cpu)).set), [PLAIN; 2]);
        assert_eq!(Parameters::new(521, Cpu(cpu | Cpu::TUNED), 1).constants[CHOICE], 0);
    }
    assert_eq!([COMB_START, COMB_EIGHT, COMB_TOP, COMB_SUMS, COMB_FOURS], [1, 2, 3, 4, 5].map(|i| i << 8));
    // as in c/fastp.h
}

// The portable arithmetic against double-and-add over the crate's add and reduce, after tests/field_test.c and number_test.c.
use crate::words::Element;

fn random(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    (*state ^ *state >> 29).wrapping_mul(0x9e3779b97f4a7c15).rotate_left(32)
}

fn plus(a: &Words, b: &Words, m: &Words) -> Words {
    reduce(&add(a, b), m)
}

/// Returns a·b modulo m, for a < m and any b.
fn times(a: &Words, b: &Words, m: &Words) -> Words {
    (0..576).rev().fold([0; 9], |z, i| plus(&plus(&z, &z, m), if b[i / 64] >> (i % 64) & 1 == 1 { a } else { &[0; 9] }, m))
}

/// Returns a residue with long runs of equal bits, or halves of words next to zero, or a power of two, or m less one.
fn edgy(state: &mut u64, m: &Words) -> Words {
    let (mut x, mut piece, kind) = ([0; 9], 0, random(state) % 12);
    if kind < 4 {
        let place = if kind < 2 { 0 } else { random(state) as usize % if m[8] == 0 { 384 } else { 520 } };
        x[place / 64] = (kind % 2 + random(state) % 2) << (place % 64);
        return if kind % 2 == 0 { x } else { reduce(&sub(m, &x).0, m) };
    }
    let fill = (random(state) & 1).wrapping_neg();
    for i in 0..18 * (kind >= 8) as usize {
        let half = if !random(state).is_multiple_of(kind - 6) { fill } else { (random(state) % 4).wrapping_sub(2) };
        x[i / 2] |= (half & 0xffffffff) << (i % 2 * 32);
    }
    for i in 0..36 * (kind < 8) as usize {
        if random(state).is_multiple_of(kind * kind * kind / 8 - 7) {
            piece = [0, 65535, random(state) & 65535][random(state) as usize % 3];
        }
        x[i / 4] |= piece << (i % 4 * 16);
    }
    let top = (0..9).rev().find(|&i| m[i] != 0).unwrap();
    x[top] &= !0 >> m[top].leading_zeros();
    x[top + 1..].fill(0);
    reduce(&x, m)
}

/// draw gives an element of a weight up to its argument. Limb i stands at bit width·i.
fn field<E: Element<L>, const L: usize>(p: &Words, width: usize, mut draw: impl FnMut(u64) -> [u64; L]) {
    let places: [Words; L] = core::array::from_fn(|i| power_of_two(width * i, p));
    let value = |x: &[u64; L]| {
        (0..L).fold([0; 9], |z, i| plus(&z, &times(&places[i], &core::array::from_fn(|j| if j == 0 { x[i] } else { 0 }), p), p))
    };
    for _ in 0..3000 {
        let (a, b, c, d) = (draw(7), draw(7), draw(3), draw(4));
        let (x, y) = (value(&a), value(&b));
        assert_eq!(E::get(&a), x);
        assert_eq!(E::get(&E::set(&x)), x);
        assert_eq!(E::get(&E::mul(&a, &b)), times(&x, &y, p), "{a:x?} {b:x?}");
        assert_eq!(E::get(&E::sqr(&a)), times(&x, &x, p), "{a:x?}");
        assert_eq!(plus(&E::get(&E::sub(&a, &b)), &y, p), x, "{a:x?} {b:x?}");
        assert_eq!(E::get(&E::add(&c, &d)), plus(&value(&c), &value(&d), p));
        assert_eq!(plus(&E::get(&E::negate(&E::set(&x), !0)), &x, p), [0; 9]);
        assert_eq!(E::get(&E::sub(&a, &a)), [0; 9]);
    }
}

#[test]
fn fields() {
    let [p384, p521] = [384, 521].map(|bits| number(&Parameters::new(bits, Cpu(0), 0).constants, SLOT * P));
    let mut state = 1;
    field::<crate::p384::P384, 6>(&p384, 64, |_| *edgy(&mut state, &p384).first_chunk().unwrap());
    field::<crate::p521::P521, 9>(&p521, 58, |weight| {
        let weight = 1 + random(&mut state) % weight;
        core::array::from_fn(|i| {
            let most = (weight * ((1 << 58) + (1 << 14))) >> (i / 8);
            [0, 1, most, most - 1, ((1 << 58) - 1) >> (i / 8), random(&mut state) % most][random(&mut state) as usize % 6]
        })
    });
}

/// A half-delta divstep on signed numbers; delta is doubled (chapter 7).
fn step(f: &mut Words, g: &mut Words, delta: &mut i32) {
    if *delta > 0 && g[0] & 1 == 1 {
        (*f, *g, *delta) = (*g, sub(&[0; 9], f).0, -*delta);
    }
    let sum = if g[0] & 1 == 1 { add(g, f) } else { *g };
    *g = core::array::from_fn(|i| sum[i] >> 1 | if i < 8 { sum[i + 1] << 63 } else { sum[8] & 1 << 63 });
    *delta += 2;
}

#[test]
fn numbers() {
    let slow = include_str!("../../testdata/slow.txt").lines().filter(|line| !line.starts_with('#')).map(|x| hex(x.as_bytes()));
    let (mut state, w) = (2, &mut Work::new());
    for (bits, q) in [(384, P), (384, N), (521, P), (521, N)] {
        let c = Parameters::new(bits, Cpu(0), 0);
        let (slots, words) = (&c.constants[SLOT * q..], bits.div_ceil(64));
        let (m, scale) = (number(slots, 0), number(&c.constants, SLOT * if q == P { ONE } else { HALF }));
        let edges: vec::Vec<_> = (0..200).map(|_| edgy(&mut state, &m)).collect();
        for a in slow.clone().filter(|a| sub(a, &m).1 == 1).chain(edges) {
            let b = edgy(&mut state, &m);
            assert_eq!(times(&mul(&a, &b, slots, words), &power_of_two(64 * words, &m), &m), times(&a, &b, &m));
            for public in [false, true] {
                let want = if a == [0; 9] { a } else { scale };
                assert_eq!(times(&inverse(&a, slots, c.field.limbs, c.field.passes, public), &a, &m), want);
            }
            // Any steps invert, but the count is proved for these. Cut short, inverse gives ±f·scale/a for their f.
            let (passes, mut f, mut g, mut delta) = (1 + random(&mut state) as usize % (c.field.passes - 2), m, a, 1);
            (0..60 * passes).for_each(|_| step(&mut f, &mut g, &mut delta));
            let want = times(&scale, &if f[8] >> 63 == 1 { sub(&[0; 9], &f).0 } else { f }, &m);
            let got = times(&inverse(&a, slots, c.field.limbs, passes, false), &a, &m);
            assert!(got == want || plus(&got, &want, &m) == [0; 9]);
            // INVERT makes the passes that it names.
            let memory = c.memory(&mut w.p);
            memory.set_slot(T0, a);
            let invert =
                INVERT | (c.field.limbs << 8 | (SLOT * T1 | passes << 11) << 16 | (SLOT * T0) << 32 | (SLOT * q) << 48) as u64;
            c.field.run(&[invert, END], memory, &[], (&[], &[]), &mut []);
            assert_eq!(memory.slot(T1), inverse(&a, slots, c.field.limbs, passes, false));
        }
    }
}

#[path = "checks.rs"]
mod checks;

/// The kernel reports what store_bypass has set, where it leaves the choice to the thread.
#[test]
#[cfg(all(not(miri), target_os = "linux"))]
#[allow(unsafe_code)]
fn bypass() {
    extern "C" {
        fn prctl(option: i32, ...) -> i32;
    }
    // SAFETY: numbers only. 52 gets the state, 53 sets it; its bits are 1 by thread, 2 on, 4 off, 8 off for good.
    let call = |option: i32, value: u64| unsafe { prctl(option, 0u64, value, 0u64, 0u64) };
    if call(52, 0) < 0 || call(52, 0) & 1 == 0 {
        return assert!(crate::store_bypass(false).is_err());
    }
    for (allowed, want) in [(false, 5), (true, 3)] {
        assert_eq!((crate::store_bypass(allowed), call(52, 0)), (Ok(()), want));
    }
    assert_eq!((call(53, 8), crate::store_bypass(true)), (0, Err(crate::Error)));
}
