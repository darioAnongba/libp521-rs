//! What results do not show: how programs treat secrets, what calls leave and touch, and refusals that no vector reaches.
use super::*;
use std::vec::Vec;

/// Each field that this processor runs, then the best with no preference (nor SVE2), all of them, and as detected.
/// Then the sets of routines that it can run.
pub fn cpus() -> [Cpu; 20] {
    let (tuned, all) = (Cpu::detect(), Cpu::detect().only(!Cpu::TUNED));
    // No core lacks an instruction of the routines in general registers and NEON.
    #[cfg(target_arch = "aarch64")]
    let tuned = Cpu(tuned.0 | Cpu::TUNED);
    let bare = Cpu(tuned.only(Cpu::IFMA | Cpu::MULX | Cpu::A64 | Cpu::PAIRS | Cpu::TUNED).0 & !Cpu::SPACED);
    [
        all.only(0),
        all.only(!(Cpu::IFMA | Cpu::AVX2 | Cpu::SVE2)),
        all.only(!Cpu::IFMA).prefer(Cpu::AVX2),
        all.only(Cpu::IFMA | Cpu::MULX | Cpu::A64),
        all.prefer(!Cpu::NARROW),
        all.prefer(!0),
        all,
        tuned,
        tuned.only(!Cpu::LANES),
        bare,
        bare.prefer(Cpu::PACED),
        bare.prefer(Cpu::SHORT),
        bare.prefer(Cpu::MIXED),
        bare.only(!Cpu::IFMA),
        bare.only(!Cpu::IFMA).prefer(Cpu::AVX2),
        bare.only(!Cpu::IFMA).prefer(Cpu::AVX2 | Cpu::PAIRS),
        bare.prefer(Cpu::AVX2),
        bare.prefer(Cpu::AVX2 | Cpu::WIDE),
        Cpu(bare.0 | Cpu::WIDE),
        Cpu(bare.0 | Cpu::LANES),
    ]
}

/// Calls f with a curve on each field.
fn each<const L: usize>(mut f: impl FnMut(Curve<'static, L>)) {
    let mut cpus = cpus().to_vec();
    cpus.dedup();
    cpus.into_iter().for_each(|cpu| f(Curve::new(vec![!0; CURVE_WORDS].leak(), &mut Work::new(), cpu).unwrap()))
}

macro_rules! both {
    ($($name:ident)*) => {
        mod p384 { $(#[test] fn $name() { super::each::<48>(super::$name) })* }
        mod p521 { $(#[test] fn $name() { super::each::<66>(super::$name) })* }
    };
}
both!(secret_programs nothing_follows_the_key guards seeds zero_denominators other_generators other_keys plain_loops fallback failed_sum prepared_pace bounds methods combs further_refusals);

/// FASTP_REQUIRE=ifma,avx2,mulx or neon,words,sve,dit,sb names what the tests have to run on.
#[test]
#[cfg(feature = "asm")]
fn required() {
    let kinds = [
        ("mulx", Kind::Mulx521),
        ("avx2", Kind::Avx2521),
        ("ifma", Kind::Ifma521),
        ("neon", Kind::Neon521),
        ("words", Kind::Words384),
        ("sve", Kind::Sve521),
    ];
    for name in std::env::var("FASTP_REQUIRE").unwrap_or_default().split_terminator(',') {
        let runs = |kind| cpus().iter().any(|&cpu| [384, 521].iter().any(|&bits| Field::choose(bits, cpu).kind == kind));
        let mode = [("dit", Cpu::DIT), ("sb", Cpu::SB)].iter().any(|&(x, bit)| x == name && Cpu::detect().0 & bit != 0);
        assert!(mode || kinds.iter().any(|&(x, kind)| x == name && runs(kind)), "no {name}");
    }
}

/// Returns code, n, d, a, b of the instructions up to END.
fn instructions(p: &[u64]) -> Vec<[usize; 5]> {
    let (mut all, mut words) = (Vec::new(), p.iter());
    while let Some(&x) = words.next().filter(|_| all.last().is_none_or(|x: &[usize; 5]| x[0] != END as usize)) {
        all.push([x & 255, x >> 8 & 255, x >> 16 & 65535, x >> 32 & 65535, x >> 48].map(|x| x as usize));
        (x & 255 == SCAN || x & 255 == CHORD || x & 255 == CHORDBY).then(|| words.next());
    }
    all
}

/// Inversions of secrets take all their steps, and those of public numbers may stop. Programs on secrets end by clearing.
fn secret_programs<const L: usize>(c: Curve<L>) {
    for i in 0..PROGRAMS {
        let (p, secret) = (instructions(&c.programs[c.start[i]..]), i <= SIGN || i >= KEY_BY && c.c.field.routed());
        let routine = p.iter().find(|x| (BASE as usize..=TIMES as usize).contains(&x[0]));
        let joins = i == ROUTINE_SUM && c.c.field.routed();
        let inversions: Vec<_> = p.iter().filter(|x| x[0] == INVERT as usize).collect();
        let divisions: usize = p.iter().map(|x| (x[0] == DIVIDE as usize) as usize + 2 * (x[0] == PAIR as usize) as usize).sum();
        assert_eq!(
            inversions.len() + divisions,
            [1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2][i] * (i < KEY_BY || secret) as usize
        );
        for &&[_, n, d, ..] in &inversions {
            assert_eq!([n & 15, n >> 4, d >> 11], [if L == 48 { 7 } else { 9 }, !secret as usize, if L == 48 { 15 } else { 20 }]);
        }
        assert_eq!(
            p.iter().any(|x| x[0] == CHECK as usize),
            secret || i == SCALARS || i == ONCE_G_SUM || i == POINT_CHECK && c.c.field.routed() || joins
        ); // step runs the others
        let pages = routine.filter(|_| secret).map(|x| x[1]);
        assert_eq!(p.last().unwrap()[..2], [END as usize, pages.unwrap_or(secret as usize)]);
        let scans = p.iter().any(|x| x[0] == SCAN as usize);
        assert_eq!(scans, i <= SIGN && routine.is_none() || i == ONCE_KEY || i == ONCE_BOTH_SUM);
        // Units with four lanes may write three elements more than they are told. The last fills with zero reach as far.
        // Other fills with zero have up to 8 elements, and STEP works in 28 (join).
        let zero = |x: &&[usize; 5]| x[0] == FILL as usize && x[3] == FIELD_AT && x[1] > 8;
        let end = |x: &[usize; 5]| (x[2] - FIELD_AT) / c.c.field.unit + if x[0] == STEP as usize { 28 } else { x[1] };
        let writes = |x: &&[usize; 5]| x[0] >= MUL as usize && x[2] >= FIELD_AT && !zero(x);
        // Around a routine only the elements below 9 and the scale, which the seed alone makes, are written.
        let low = |x: &[usize; 5]| end(x) <= 9 || x[2] >= FIELD_AT + SCALE.at * c.c.field.unit && end(x) <= SCALE.at + 2;
        if pages.is_some() {
            assert!(
                p.iter().filter(writes).all(low) && p.iter().any(|x| x[0] == FILL as usize && x[1] >= 8 && end(x) == x[1] + 1)
            );
            continue;
        }
        assert!(!secret || p.iter().filter(zero).map(end).max() >= p.iter().filter(writes).map(|x| end(x) + 3).max());
    }
}

/// Calls f with each operation on secrets, as a function of the work area, d and the seed.
fn operations<const L: usize>(c: &Curve<L>, mut f: impl FnMut(&dyn Fn(&mut Work, &Secret<L>, &Seed) -> bool)) {
    let w = &mut Work::new();
    let q = c.public_key(w, &Secret([1; L])).unwrap();
    let peer = c.prepare_peer(w, vec![0; PEER_WORDS], &q, &Secret([7; 32])).unwrap();
    f(&|w, d, _| c.public_key(w, d).is_ok());
    f(&|w, d, _| c.sign(w, d, d, &d.0[..48]).is_ok());
    f(&|w, d, seed| c.ecdh(w, &mut Secret::zero(), d, &q, seed).is_ok());
    f(&|w, d, _| c.ecdh_prepared(w, &mut Secret::zero(), d, &peer).is_ok());
    let e = c.extend(vec![0; public::EXTRA_WORDS].leak(), w).unwrap();
    let eight = |d: &Secret<L>| public::Secrets(core::array::from_fn(|i| if i == 5 { d.0 } else { [1; L] }));
    f(&|w, d, seed| e.multiply(w, &mut public::Secrets([[0; L]; 2]), d, &q, seed).is_ok());
    f(&|w, d, _| e.public_keys8(w, &mut [[[0; L]; 2]; 8], &eight(d)).is_ok());
    f(&|w, d, _| e.sign8(w, &mut [[[0; L]; 2]; 8], &eight(d), &eight(d), &d.0[..48].repeat(8)).is_ok());
}

/// The work area comes out the same for other keys, refused ones too, from one that was not zero.
fn nothing_follows_the_key<const L: usize>(c: Curve<L>) {
    operations(&c, |call| {
        let left = [[1, 2], [1, 0x93], [0, 0], [255, 255]].map(|[top, x]| {
            let (mut w, mut d) = (Box::new(Work::new()), Secret([x; L]));
            (w.p.m.0, w.p.op, w.once) = ([0x5a5a; MEMORY], [0x5a; PIECE], [0xa5; ONCE_WORDS]);
            d.0[0] = top;
            assert_eq!(call(&mut w, &d, &Secret([9; 32])), top == 1);
            assert!(w.p.m.0[..FIELD_AT].iter().all(|&x| x == 0));
            w
        });
        assert!(left.iter().all(|w| w.p.m.0 == left[0].p.m.0 && w.once == left[0].once && w.p.op == left[0].p.op));
    })
}

const GUARD: u64 = 0x6775_6172_6421;

/// Calls f with n words at each place in a cache line, and with one word less, and looks at the words around them.
fn guarded(n: usize, mut f: impl FnMut(&mut [u64]) -> bool) {
    for at in 64..72 {
        let mut words = vec![GUARD; n + 136];
        assert!(!f(&mut words[at..at + n - 1]) && words.iter().all(|&x| x == GUARD));
        assert!(f(&mut words[at..at + n]));
        let start = at + aligned(&words[at..], 0).unwrap();
        assert!(words[start..].as_ptr() as usize % 64 == 0 && start < at + 8);
        assert!(words[..start].iter().chain(&words[start + n - 7..]).all(|&x| x == GUARD));
    }
}

/// Nothing is written outside the words given, and tables start on a cache line.
fn guards<const L: usize>(c: Curve<L>) {
    #[repr(C)]
    struct Around<T>([u64; 64], T, [u8; 512]);
    fn around<T>(x: T) -> Box<Around<T>> {
        Box::new(Around([GUARD; 64], x, [3; 512]))
    }
    let (mut w, mut x, d, cpu) = (around(Work::new()), around(Secret::zero()), Secret([1; L]), Cpu(c.c.constants[CPU] as u32));
    assert!([c.public, c.secret, c.programs].iter().all(|t| t.as_ptr() as usize % 64 == 0));
    let q = c.public_key(&mut w.1, &d).unwrap();
    let rs = c.sign(&mut w.1, &d, &d, &[5; 200]).unwrap();
    guarded(CURVE_WORDS, |words| {
        Curve::<L>::new(words, &mut w.1, cpu).is_ok_and(|c| c.verify(&mut w.1, &q, &[5; 200], &rs).is_ok())
    });
    guarded(KEY_WORDS, |words| {
        c.prepare_key(&mut w.1, words, &q).is_ok_and(|k| c.verify_prepared(&mut w.1, &k, &[5; 200], &rs).is_ok())
    });
    guarded(PEER_WORDS, |words| {
        let peer = c.prepare_peer(&mut w.1, words, &q, &Secret([7; 32])).map(core::mem::ManuallyDrop::new); // or all is cleared
        peer.is_ok_and(|p| c.ecdh_prepared(&mut w.1, &mut x.1, &d, &p).is_ok())
    });
    c.ecdh(&mut w.1, &mut x.1, &d, &q, &Secret([7; 32])).unwrap();
    assert!((w.0, w.2, x.0, x.2) == ([GUARD; 64], [3; 512], [GUARD; 64], [3; 512]));
}

/// The tables lie over 2^256 plus the seed: the first entry of a peer's is x·F² for the x of a table over 1.
fn seeds<const L: usize>(c: Curve<L>) {
    let (w, seed) = (&mut Work::new(), Secret(core::array::from_fn(|i| 1 + i as u8)));
    let (q, p, f) =
        (c.public_key(w, &Secret([1; L])).unwrap(), number(&c.c.constants, SLOT * P), from_bytes(&[&[1], &seed.0[..]].concat()));
    let peer = c.prepare_peer(w, vec![0; PEER_WORDS], &q, &seed).unwrap();
    let plain = c.prepare(w, vec![0; PEER_WORDS], PEER_WORDS, SECRET, &q, &[0; 32], false).unwrap();
    let [blind, plain] = [&peer.0, &plain].map(|comb| {
        let at = (FIELD_AT as u64) << 16;
        let scan =
            [SCAN | 4 << 8 | at | (FIELD_AT as u64 + 96) << 32, ((c.c.shapes[SECRET].at[1] / c.c.field.entry) as u64) << 32];
        let program = [scan[0], scan[1], GET | 1 << 8 | ((SLOT * T0) as u64) << 16 | at << 16, END];
        c.c.memory(&mut w.p).0[DIGITS_AT] = 0;
        c.c.field.run(&program, &mut w.p.m, &comb.words[comb.start..], (&[], &[]), &mut []);
        w.p.m.slot(T0)
    });
    assert_eq!(blind, times(&plain, &times(&f, &f, &p), &p));
    assert_eq!(peer.0.words[peer.0.start + SEED_AT..][..4], f[..4]);
    if c.c.field.routine(TIMES).number != 0 {
        // The routine finds the point over the factor, where it takes one.
        let (p0, m) = (&c.programs[c.start[ECDH_BY]..], c.c.memory(&mut w.p));
        let at = p0.iter().position(|x| x & 255 == TIMES).unwrap();
        [(POINT, q.words()[0]), (POINT + 1, q.words()[1]), (POINT + 2, power(0)), (T2, f)]
            .into_iter()
            .for_each(|(i, x)| m.set_slot(i, x));
        c.c.field.run(&[&p0[..at], &[END]].concat(), m, &[], (&[1; L], &[]), &mut []);
        let z = f;
        let zz = times(&z, &z, &p);
        let want = [times(&q.words()[0], &zz, &p), times(&q.words()[1], &times(&zz, &z, &p), &p), z];
        assert_eq!([0, 1, 2].map(|i| m.slot(POINT + i)), want);
        return;
    }
    let mut tables = |seed: &Seed| c.ecdh(w, &mut Secret::zero(), &Secret([1; L]), &q, seed).map(|_| w.once).unwrap();
    let first = tables(&seed);
    for i in 0..32 {
        let mut other = Secret(seed.0);
        other.0[i] ^= 128;
        assert!(tables(&other).iter().zip(first).filter(|(x, y)| *x != y).count() > 150);
    }
}

/// Returns G, a digest and a signature under the key G with r as the digest, so that both multiples are the same.
fn equal_multiples<const L: usize>(c: &Curve<L>) -> (Point<L>, Vec<u8>, Signature<L>) {
    let (w, mut one) = (&mut Work::new(), Secret::zero());
    one.0[L - 1] = 1;
    let nonces = (2..).map(|x| Secret(core::array::from_fn(|i| x * (i > 0) as u8)));
    let (r, k) = nonces.map(|k| (c.sign(w, &one, &k, &[]).unwrap().0[0], k)).find(|(r, _)| L == 48 || r[0] == 0).unwrap();
    let e = &r[L / 66..]; // 65 bytes are taken whole
    (c.public_key(w, &one).unwrap(), e.to_vec(), c.sign(w, &one, &k, e).unwrap())
}

/// If the merged sum is undecided, the multiples are added apart: others, one alone, equal ones and opposite ones.
fn fallback<const L: usize>(mut c: Curve<L>) {
    let (w, d, (g, e, equal)) = (&mut Work::new(), Secret([1; L]), equal_multiples(&c));
    let q = c.public_key(w, &d).unwrap();
    let y = sub(&number(&c.c.constants, SLOT * P), &from_bytes(&g.0[1])).0;
    let opposite = Point([g.0[0], core::array::from_fn(|i| (y[(L - 1 - i) / 8] >> ((L - 1 - i) % 8 * 8)) as u8)]);
    assert!(c.verify(w, &g, &e, &equal).is_ok() && c.verify(w, &opposite, &e, &equal).is_err());
    let zero = WADD | ((SLOT * T3) as u64) << 16 | ((SLOT * ZERO) as u64) << 32 | ((SLOT * ZERO) as u64) << 48;
    let at = c.programs.len() + OPEN_WORDS;
    (c.start[ONCE_BOTH_SUM], c.start[ROUTINE_SUM]) = (at, at);
    c.programs = [c.programs, &[END; OPEN_WORDS], &[zero, END]].concat().leak();
    for digest in (0..70).map(|n| &[1; 70][..n]) {
        let rs = c.sign(w, &d, &d, digest).unwrap();
        assert!(c.verify(w, &q, digest, &rs).is_ok() && c.verify(w, &g, digest, &rs).is_err());
    }
    assert!(c.verify(w, &g, &e, &equal).is_ok() && c.verify(w, &g, &e, &Signature([equal.0[0]; 2])).is_err());
    assert!(c.verify(w, &opposite, &e, &equal).is_err());
}

/// verify refuses ahead of the sum by routines. If that sum fails, it goes on by the comb of the point.
fn failed_sum<const L: usize>(mut c: Curve<L>) {
    let (w, d, at) = (&mut Work::new(), Secret([1; L]), c.programs.len() + OPEN_WORDS);
    let (q, rs) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &d, &[1]).unwrap());
    for off in [[q.0[0]; 2], [[255; L], q.0[1]], [q.0[0], [255; L]]] {
        assert!(c.verify(w, &Point(off), &[1], &rs).is_err());
    }
    assert!(c.verify(w, &q, &[1], &Signature([[0; L], rs.0[1]])).is_err());
    let fail = CHECK | ((SLOT * ZERO) as u64) << 32 | ((SLOT * P) as u64) << 48;
    (c.start[ONCE_G_SUM], c.start[ROUTINE_SUM]) = (at, at);
    c.programs = [c.programs, &[END; OPEN_WORDS], &[fail, END]].concat().leak();
    assert!(c.verify(w, &q, &[1], &rs).is_ok() && c.verify(w, &q, &[2], &rs).is_err());
}

/// Calls on kept tables follow SHORT and MIXED, and have no pace on P-384. Only the first run of a call asks for the code.
#[test]
fn pace() {
    let w = &mut Work::new();
    let cases = [(384, 0, 0), (521, Cpu::SHORT, WIDE), (384, Cpu::PACED, 0), (521, Cpu::PACED, PACED)];
    for (bits, cpu, want) in cases.into_iter().chain([(384, Cpu::SHORT, 0), (384, Cpu::MIXED, WIDE), (521, Cpu::MIXED, PACED)]) {
        let c = Parameters::new(bits, Cpu(cpu), 0);
        assert_eq!(c.memory_for_tables(&mut w.p).0[PACE], want | COLD);
        c.digest_of(&mut w.p.m, &[]);
        assert_eq!(w.p.m.0[PACE], want);
    }
    let tuned = Cpu::IFMA | Cpu::MULX | Cpu::TUNED;
    for (cpu, base, sum) in [(Cpu::MIXED, PACED | RUNS, RUNS), (Cpu::PACED, PACED, PACED)] {
        let c = Parameters::new(521, Cpu(tuned | cpu), 0);
        if c.field.has(BASE) {
            assert_eq!(c.memory_for_base(&mut w.p).0[PACE], base | COLD | NO_LOOPS | NO_INVERT);
            let m = c.memory(&mut w.p);
            c.lean_for_sum(m);
            assert_eq!(m.0[PACE], sum | COLD);
        }
    }
    let c = P384::new(vec![0; CURVE_WORDS].leak(), w, Cpu(Cpu::WIDE)).unwrap();
    c.step(COMPARE, c.c.memory(&mut w.p), &[]);
    assert_eq!(w.p.m.0[PACE], WIDE);
}

/// Tables fit their words, and the runs of MUL to SCAN the memory (tests/program_test.c follows all operands). A dropped
/// peer leaves nothing.
fn bounds<const L: usize>(c: Curve<L>) {
    let ([public, secret, once, _], f) = (c.c.shapes, c.c.field);
    assert!(public.at[public.count + 1] <= KEY_WORDS - 7 && secret.at[secret.count + 1] <= SEED_AT && once.at[1] <= ONCE_WORDS);
    let (w, mut words) = (&mut Work::new(), vec![0; KEY_WORDS]);
    let fits = |top: usize| top + 3 <= if f.unit == 1 { CAPACITY } else { (MEMORY - FIELD_AT) / f.unit };
    for i in 0..PROGRAMS {
        for x in instructions(&c.programs[c.start[i]..]).iter().filter(|x| (MUL as usize..=SCAN as usize).contains(&x[0])) {
            let b = if x[0] <= SUB as usize { x[4] } else { 0 }; // else nothing, a stride or a digit
            assert!(fits((x[2].max(x[3]).max(b) - FIELD_AT) / f.unit + x[1]));
        }
    }
    let q = c.public_key(w, &Secret([1; L])).unwrap();
    assert!(c.prepare_key(w, &mut words[..], &q).is_ok() && fits(w.p.top));
    assert!(c.prepare_peer(w, &mut words[..], &q, &Secret([7; 32])).is_ok() && fits(w.p.top));
    assert!(words.iter().all(|&x| x == 0) && size_of::<Work>() <= 70 << 10);
}

/// The other methods give the results of the first, also where a last addition of their own would fail (c/windows.c).
fn methods<const L: usize>(c: Curve<L>) {
    let (w, cpu, n) = (&mut Work::new(), Cpu(c.c.constants[CPU] as u32), PARAMETERS[L / 66][1]);
    let q = c.public_key(w, &Secret([1; L])).unwrap();
    assert!(Curve::<L>::with(&mut vec![0; CURVE_WORDS], w, cpu, CHAINS.len() + 1).is_err());
    use crate::method::*;
    assert!([SEVEN, SEVEN_FIRST, EIGHT, SLOPE, SIX, PAIRED, TRIPLED, NINE, SPLIT, ROUNDS].into_iter().eq(1..=CHAINS.len()));
    for method in 1..=CHAINS.len() {
        let other = Curve::<L>::with(vec![0; CURVE_WORDS].leak(), w, cpu, method).unwrap();
        let (tables, teeth) = (CHAINS[method - 1][0] as usize, CHAINS[method - 1][1] as usize);
        let gap = if tables == 4 { teeth * c.c.field.bits.div_ceil(16) } else { teeth };
        let offset: Words = array(|i| other.programs[other.windows[0] - 27 + i]);
        let mut bad = add(&offset, &n);
        (0..tables * teeth).map(|i| gap * (i / teeth) + i % teeth).for_each(|i| bad[i / 64] ^= 1 << (i % 64));
        bad = reduce(&sub(&bad, &offset).0, &n);
        bad = reduce(&add(&bad, &bad), &n);
        for k in [bad, sub(&n, &bad).0, power(0), power(300), sub(&n, &power(1)).0] {
            let (d, mut x) =
                (Secret(array(|i| (k[(L - 1 - i) / 8] >> ((L - 1 - i) % 8 * 8)) as u8)), [Secret::zero(), Secret::zero()]);
            assert!(c.ecdh(w, &mut x[0], &d, &q, &Secret([3; 32])).is_ok());
            assert!(other.ecdh(w, &mut x[1], &d, &q, &Secret([4; 32])).is_ok() && x[0].0 == x[1].0);
        }
    }
}

/// What the further calls refuse leaves zeros, and teeth that meet are left to verify.
fn further_refusals<const L: usize>(c: Curve<L>) {
    let (w, d, [p, n, ..]) = (&mut Work::new(), Secret([1; L]), PARAMETERS[L / 66]);
    let bytes = |x: Words| -> [u8; L] { core::array::from_fn(|i| (x[(L - 1 - i) / 8] >> ((L - 1 - i) % 8 * 8)) as u8) };
    let e = c.extend(vec![0; public::EXTRA_WORDS].leak(), w).unwrap();
    let (q, rs) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &d, &[1]).unwrap());
    let (off, mut product, mut two) = (Point([q.0[0]; 2]), public::Secrets([[1; L]; 2]), [q; 2]);
    assert!(e.multiply(w, &mut product, &d, &off, &Secret([7; 32])).is_err() && product.0 == [[0; L]; 2]);
    assert!(w.p.m.0[..FIELD_AT].iter().all(|&x| x == 0));
    assert!(e.multiples(w, &mut two, &off).is_err() && two == [Point([[0; L]; 2]); 2]);
    let opposite = Point([q.0[0], bytes(sub(&p, &q.words()[1]).0)]);
    assert!(
        e.verify_multiples(w, &[q, opposite], &[1], &rs).is_ok() && e.verify_multiples(w, &[opposite, q], &[1], &rs).is_err()
    );
    // x may lie between n and p, but not above p.
    let mut read = |x: Words| e.decompress(w, &mut two[..1], &[&[2], &bytes(x)[..]].concat()).is_ok();
    let between = (0..20).map(|i| add(&n, &power(i))).find(|&x| read(x)).unwrap();
    let small = (0..20).map(power).find(|&x| read(x)).unwrap();
    assert!(read(between) && !read(add(&small, &p)));
    // The same for the point of ecdh and verify, whichever way it goes.
    read(small);
    let above = Point([bytes(add(&small, &p)), two[0].0[1]]);
    assert!(c.ecdh(w, &mut Secret::zero(), &d, &two[0], &Secret([7; 32])).is_ok());
    assert!(c.ecdh(w, &mut Secret::zero(), &d, &above, &Secret([7; 32])).is_err() && c.check_point(w, &above).is_err());
    for call in 0..2 {
        // also where the work area holds a point that passes
        [(POINT, q.words()[0]), (POINT + 1, q.words()[1]), (POINT + 2, power(0)), (T2, power(0)), (T3, c.c.b)]
            .into_iter()
            .for_each(|(i, x)| w.p.m.set_slot(i, x));
        let seed = Secret([7; 32]);
        assert!(
            if call == 0 { c.ecdh(w, &mut Secret::zero(), &d, &above, &seed) } else { c.verify(w, &above, &[1], &rs) }.is_err()
        );
    }
    assert_eq!(public::ROOM_WORDS, 24 * 64 * 22);
    // [0]G = R + [0]A holds for no R, and [s]G + [−h]A may be the point at infinity.
    let (g, one) = (c.public_key(w, &Secret(bytes(power(0)))).unwrap(), bytes(power(0)));
    assert!(e.check_claim(w, &public::Claim { key: g, r: g, s: one, h: one }).is_err());
    assert!(e.check_claim(w, &public::Claim { key: g, r: g, s: bytes(power(1)), h: one }).is_ok());
    assert!(e.check_claim(w, &public::Claim { key: q, r: g, s: [0; L], h: [0; L] }).is_err());
}

/// Verification under a prepared key is paced with MIXED and, on P-521, with SHORT.
fn prepared_pace<const L: usize>(mut c: Curve<L>) {
    let (w, d) = (&mut Work::new(), Secret([1; L]));
    let (q, rs) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &d, &[1]).unwrap());
    let key = c.prepare_key(w, vec![0; KEY_WORDS], &q).unwrap();
    c.c.constants[PACE] = 0;
    let [short, mixed] = if L == 66 { [WIDE | PACED, PACED] } else { [0, WIDE | PACED] };
    for (cpu, want) in [(0, 0), (Cpu::SHORT, short), (Cpu::MIXED, mixed)] {
        c.c.constants[CPU] = c.c.constants[CPU] & !((Cpu::SHORT | Cpu::MIXED) as u64) | cpu as u64;
        assert!(c.verify_prepared(w, &key, &[1], &rs).is_ok() && w.p.m.0[PACE] == want);
    }
}

/// A program that runs as it is written is cut before it is full, and not in a loop.
#[test]
fn pieces() {
    let (c, p) = (Parameters::new(384, Cpu(0), 0), &mut Work::new().p);
    c.memory(p);
    for (code, length, cut) in
        [(REPEAT, PIECE - 128, true), (REPEAT, PIECE - 129, false), (ADD, PIECE - 2, true), (ADD, PIECE - 3, false)]
    {
        p.open(c.field, true);
        p.length = length;
        p.emit(code, 1, FIELD_AT, FIELD_AT, FIELD_AT);
        assert_eq!(p.length, if cut { 1 } else { length + 1 });
        p.op.fill(END);
    }
}

/// A sum that met equal x-coordinates is refused, in secret and in public. Tables of zeros make such a sum.
fn zero_denominators<const L: usize>(mut c: Curve<L>) {
    let (w, d, mut x) = (&mut Work::new(), Secret([1; L]), Secret([1; L]));
    let zeros = Peer(Comb { words: vec![0; PEER_WORDS], start: 0, field: c.c.field.kind, method: c.c.method >> 8 });
    assert!(c.ecdh_prepared(w, &mut x, &d, &zeros).is_err() && x.0 == [0; L]);
    let (q, rs) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &d, &[1]).unwrap());
    let (g, e, equal) = equal_multiples(&c); // both combs give the same points: undecided, so the key's point is read
    let mut key = c.prepare_key(w, vec![0; KEY_WORDS], &g).unwrap();
    assert!(c.verify_prepared(w, &key, &e, &equal).is_ok());
    key.1 = q;
    assert!(c.verify_prepared(w, &key, &e, &equal).is_err());
    let m = c.c.memory(&mut w.p);
    m.0[FIELD_AT..].fill(0);
    m.set_slot(T0, hex(b"1"));
    for i in [1, 3] {
        let set = SET | 1 << 8 | ((FIELD_AT + (RESULT.at + i) * c.c.field.unit) as u64) << 16 | ((SLOT * ONE) as u64) << 32;
        c.c.field.run(&[set, END], m, &[], (&[], &[]), &mut []);
    }
    assert!(c.compare(m).is_err());
    let mut two = Secret::zero();
    two.0[L - 1] = 2;
    c.ecdh(w, &mut x, &two, &q, &Secret([0; 32])).unwrap();
    if c.c.field.set != 0 {
        return; // routines have tables of their own
    }
    c.public = vec![0; KEY_WORDS].leak();
    c.secret = c.public;
    assert!(c.verify(w, &q, &[1], &Signature([x.0; 2])).is_err()); // would pass if the zero were taken for equal points
    assert!(c.public_key(w, &d).is_err() && c.sign(w, &d, &d, &[1]).is_err() && c.verify(w, &q, &[1], &rs).is_err());
}

/// In place of G, a point with x = 0 gives r = 0 for k = 1, and one with x above n gives r = x − n.
fn other_generators<const L: usize>(mut c: Curve<L>) {
    if c.c.field.set != 0 {
        return;
    }
    let (w, mut k) = (&mut Work::new(), Secret::zero());
    let [p, n] = [P, N].map(|i| number(&c.c.constants, SLOT * i));
    let quarter = shift_right(add(&p, &hex(b"1")), 2);
    k.0[L - 1] = 1;
    for (x, r) in [([0; 9], None), (add(&n, &hex(b"4")), Some(hex(b"4")))] {
        let yy = plus(&times(&plus(&times(&x, &x, &p), &sub(&p, &hex(b"3")).0, &p), &x, &p), &PARAMETERS[L / 66][2], &p);
        let y = (0..521).rev().fold(hex(b"1"), |y, i| {
            times(&times(&y, &y, &p), &if quarter[i / 64] >> (i % 64) & 1 == 1 { yy } else { hex(b"1") }, &p)
        });
        let tables = vec![0; PEER_WORDS].leak();
        c.comb_of(&mut w.p, SECRET, tables, [x, y], &[0; 32], false).unwrap();
        c.secret = tables;
        assert_eq!(from_bytes(&c.public_key(w, &k).unwrap().0[0]), x);
        assert_eq!(c.sign(w, &k, &k, &[1]).ok().map(|rs| from_bytes(&rs.0[0])), r);
    }
}

/// Keys and peers of another field, or cut short, are refused, and the output is cleared. The tables decide alone.
fn other_keys<const L: usize>(c: Curve<L>) {
    let (w, d, other) = (&mut Work::new(), Secret([1; L]), if c.c.field.kind == Kind::P384 { Kind::P521 } else { Kind::P384 });
    let (q, rs) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &d, &[1]).unwrap());
    let (mut key, mut peer) = (
        c.prepare_key(w, vec![0; KEY_WORDS], &q).unwrap(),
        c.prepare_peer(w, vec![0; PEER_WORDS], &q, &Secret([7; 32])).unwrap(),
    );
    let mut shared = Secret::zero();
    c.ecdh(w, &mut shared, &d, &q, &Secret([0; 32])).unwrap();
    key.1 = Point([[0; L]; 2]);
    for (field, cut, ok) in [(other, 0, false), (c.c.field.kind, 0, true), (c.c.field.kind, 1, false)] {
        let (mut x, w) = (Secret([1; L]), &mut Work::new());
        (w.p.m.0, w.p.op, w.once) = ([3; MEMORY], [3; PIECE], [3; ONCE_WORDS]);
        (key.0.field, peer.0.field) = (field, field);
        key.0.words.truncate(KEY_WORDS - cut);
        peer.0.words.truncate(PEER_WORDS - cut);
        assert_eq!(c.verify_prepared(w, &key, &[1], &rs).is_ok(), ok);
        assert!(c.ecdh_prepared(w, &mut x, &d, &peer).is_ok() == ok && x.0 == if ok { shared.0 } else { [0; L] });
    }
}

/// Tables serve as well if the doublings are written as loops.
fn plain_loops<const L: usize>(mut c: Curve<L>) {
    let w = &mut Work::new();
    let (q, rs) = (c.public_key(w, &Secret([1; L])).unwrap(), c.sign(w, &Secret([1; L]), &Secret([1; L]), &[1]).unwrap());
    c.c.field.last = NEXT;
    let key = c.prepare_key(w, vec![0; KEY_WORDS], &q).unwrap();
    assert!(c.verify_prepared(w, &Key(key.0, Point([[0; L]; 2])), &[1], &rs).is_ok());
}

/// All layouts give the same results, and refuse one another's keys and peers.
fn combs<const L: usize>(c: Curve<L>) {
    let (w, d, seed, cpu) = (&mut Work::new(), Secret([1; L]), Secret([7; 32]), Cpu(c.c.constants[CPU] as u32));
    let (q, rs, mut x) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &d, &[1]).unwrap(), [Secret::zero(), Secret::zero()]);
    let (key, peer) =
        (c.prepare_key(w, vec![0; KEY_WORDS], &q).unwrap(), c.prepare_peer(w, vec![0; PEER_WORDS], &q, &seed).unwrap());
    c.ecdh_prepared(w, &mut x[0], &d, &peer).unwrap();
    let mut words = vec![0; CURVE_WORDS];
    for method in [0, COMB_START, COMB_EIGHT, COMB_TOP, COMB_SUMS, COMB_FOURS] {
        let with = Curve::<L>::with(&mut words, w, cpu, method).unwrap();
        assert!(with.public_key(w, &d).unwrap().0 == q.0 && with.sign(w, &d, &d, &[1]).unwrap().0 == rs.0);
        let own = with.prepare_peer(w, vec![0; PEER_WORDS], &q, &seed).unwrap();
        assert!(with.ecdh_prepared(w, &mut x[1], &d, &own).is_ok() && x[0].0 == x[1].0);
        let own = with.prepare_key(w, vec![0; KEY_WORDS], &q).unwrap();
        assert!(with.verify_prepared(w, &own, &[1], &rs).is_ok());
        assert_eq!(with.verify_prepared(w, &key, &[1], &rs).is_ok(), method >> 8 == c.c.method >> 8);
        assert_eq!(with.ecdh_prepared(w, &mut x[1], &d, &peer).is_ok(), method >> 8 == c.c.method >> 8);
    }
    assert!(
        Curve::<L>::with(&mut words, w, cpu, COMB_FOURS + 256).is_err() && Curve::<L>::with(&mut words, w, cpu, 255).is_err()
    );
}

/// Digits, bit by bit: they carry the tag, and leave the digits before them alone.
#[test]
fn marked_digits() {
    let (mut state, m) = (3, &mut Work::new().p.m);
    for (columns, lo, top, d) in [(4, 0, 5, 0), (6, 82, 87, 7), (64, 0, 5, 8), (87, 0, 5, 2), (8, 58, 65, 1), (5, 3, 16, 0)] {
        let u: Words = core::array::from_fn(|_| random(&mut state));
        m.0[DIGITS_AT..FIELD_AT].fill(!0);
        digits(m, d, &u, columns, lo, top);
        for j in 0..columns {
            let bit = |v: usize| u[(columns * v + j) / 64] >> ((columns * v + j) % 64) & 1;
            let index = (lo..top).fold(0, |x, v| x | (bit(v) ^ bit(top) ^ 1) << (v - lo));
            let want = index << 1 | (bit(top) ^ 1);
            assert_eq!([m.0[DIGITS_AT + (d + j) / 4] >> ((d + j) % 4 * 16) & 65535, m.digit(d + j)], [want | 32768, want]);
        }
        assert!((0..d).all(|i| m.digit(i) == 32767));
    }
}

/// Small facts that no other test reaches.
#[test]
fn forms() {
    assert_eq!(Error.to_string(), "input refused or signature not valid");
    assert_eq!(Signature([[1; 48], [2; 48]]).as_ref(), [[1; 48], [2; 48]].concat());
    assert!(Work::default().p.m.0.iter().all(|&x| x == 0) && Secret::<3>::zero().0 == [0; 3]);
    #[allow(unsafe_code)]
    let five = unsafe { Cpu::from_bits(5) };
    assert_eq!(five.bits(), 5);
    assert!(!is_zero(&[1, 1, 0, 0, 0, 0, 0, 0, 0]) && crate::other::detect() == 0);
    let (c, x) = (Parameters::new(384, Cpu(0), 0), [1 << 60, 1 << 56, 0, 0, 0, 0, 0, 0, 0]); // equal limbs after a pass
    assert_eq!(
        inverse(&x, &c.constants, c.field.limbs, c.field.passes, true),
        inverse(&x, &c.constants, c.field.limbs, c.field.passes, false)
    );
    let x = hex(b"f461d454e49f9d3a"); // f·d ends above p and next to it modulo 64, found by a search
    assert_eq!(times(&x, &inverse(&x, &c.constants, c.field.limbs, c.field.passes, false), &number(&c.constants, 0)), hex(b"1"));
    assert_eq!(in_range(&inverse(&x, &c.constants, c.field.limbs, c.field.passes, false), &number(&c.constants, 0)), 1);
    let m = &mut Memory([3; MEMORY]);
    m.0[..FIELD_AT].fill(0);
    c.field.run(&[SET | 1 << 8 | (FIELD_AT as u64) << 16, END], m, &[], (&[], &[]), &mut []);
    assert!(m.0[FIELD_AT + 6..].iter().all(|&x| x == 3)); // SET writes one element
    let bits = [Cpu::IFMA, Cpu::MULX, Cpu::A64, Cpu::DIT, Cpu::SB, Cpu::AVX2, Cpu::PACED, Cpu::WIDE, Cpu::PAIRS];
    let more = [Cpu::SPACED, Cpu::SHORT, Cpu::SVE2, Cpu::AVX512, Cpu::MIXED, Cpu::NARROW];
    assert_eq!(more, core::array::from_fn(|i| 512 << i));
    assert_eq!([Cpu::TUNED, Cpu::LANES], [1 << 16, 1 << 18]);
    assert_eq!(bits, core::array::from_fn(|i| 1 << i)); // as in c/fastp.h and gen/
    for cpu in 0..16384 {
        let k = Parameters::new(384, Cpu(cpu), 0).constants;
        assert_eq!([k[CPU], k[MODE], k[PACE]], [cpu as u64, (cpu & 280) as u64, (cpu >> 6 & 11 | 4) as u64]);
    }
}

/// The portable machine runs under DIT if the processor is said to have it, and puts it back.
#[test]
#[cfg(target_arch = "aarch64")]
#[allow(unsafe_code)]
fn independent_timing() {
    fn dit(set: Option<u64>) -> u64 {
        let mut x = set.unwrap_or(0);
        set.inspect(|x| unsafe { core::arch::asm!("msr s3_3_c4_c2_5, {0}", in(reg) *x) });
        unsafe { core::arch::asm!("mrs {0}, s3_3_c4_c2_5", inout(reg) x) };
        x
    }
    struct Probe;
    impl crate::words::Entry<1> for Probe {
        fn negate(a: &[u64; 1], _: u64) -> [u64; 1] {
            *a
        }
        fn canonical(a: &[u64; 1]) -> [u64; 1] {
            *a
        }
    }
    impl Element<1> for Probe {
        fn mul(a: &[u64; 1], _: &[u64; 1]) -> [u64; 1] {
            *a
        }
        fn sqr(_: &[u64; 1]) -> [u64; 1] {
            [dit(None)]
        }
        fn add(a: &[u64; 1], _: &[u64; 1]) -> [u64; 1] {
            *a
        }
        fn sub(a: &[u64; 1], _: &[u64; 1]) -> [u64; 1] {
            *a
        }
        fn set(_: &Words) -> [u64; 1] {
            [0]
        }
        fn get(_: &[u64; 1]) -> Words {
            [0; 9]
        }
    }
    let (m, all, at) = (&mut Work::new().p.m, Cpu::detect().0, FIELD_AT as u64);
    for (cpu, before) in [0, Cpu::DIT, Cpu::DIT | Cpu::SB, Cpu::SB].iter().flat_map(|x| [(x & all, 0), (x & all, 1 << 24)]) {
        if all & Cpu::DIT != 0 {
            m.0[CPU] = cpu as u64;
            dit(Some(before));
            crate::words::run::<Probe, 1>(&[SQR | 1 << 8 | at << 16 | at << 32, END | 1 << 8], m, &[], (&[], &[]), &mut []);
            assert_eq!([m.0[FIELD_AT], dit(None)], [if cpu & Cpu::DIT != 0 { 1 << 24 } else { before }, before]);
            dit(Some(0));
        }
    }
}

/// clear_registers zeroes, from all ones, the registers that a callee may change. Of 0 to 15 on x86-64 this reads xmm, and
/// ymm in builds with AVX2.
#[test]
#[cfg(all(any(target_arch = "x86_64", target_arch = "aarch64"), target_os = "linux", not(any(feature = "fixed-x18", miri))))]
#[allow(unsafe_code)]
fn registers() {
    extern "C" fn clear(cpu: u64) {
        crate::arch::clear_registers(cpu)
    }
    let (mut left, cpu) = ([0u64; 240], Cpu::detect().0 as u64);
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!(
            ".irp r,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18", "mov x\\r, -1", ".endr",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "movi v\\r\\().16b, 255", ".endr",
            "cmp x0, x1", "bl {clear}", "mrs x21, nzcv", "eor x21, x21, 0x60000000", "str x21, [x20], 8",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18", "str x\\r, [x20], 8", ".endr",
            ".irp r,0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "str q\\r, [x20], 16", ".endr",
            ".irp r,8,9,10,11,12,13,14,15", "st1 {{v\\r\\().d}}[1], [x20], 8", ".endr",
            clear = sym clear, in("x0") cpu | 1 << 40, inout("x20") left.as_mut_ptr() => _, out("x21") _, out("x18") _,
            out("v8") _, out("v9") _, out("v10") _, out("v11") _, out("v12") _, out("v13") _, out("v14") _, out("v15") _, clobber_abi("C"))
    };
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!(
            ".irp r,rax,rcx,rdx,rsi,r8,r9,r10,r11; mov \\r, -1; .endr",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15; pcmpeqd xmm\\r, xmm\\r; .if {avx}; vpcmpeqd ymm\\r, ymm\\r, ymm\\r; .endif; .endr",
            "test edi, 4096; jz 2f",
            ".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31; vpternlogd zmm\\r, zmm\\r, zmm\\r, 255; .endr",
            ".irp r,0,1,2,3,4,5,6,7; kxnorw k\\r, k\\r, k\\r; .endr",
            "2: call {clear}",
            ".irp r,rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11; mov [r12], \\r; add r12, 8; .endr",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15; movdqu [r12], xmm\\r; .if {avx}; vmovdqu [r12], ymm\\r; .endif; add r12, 32; .endr",
            "test r13d, 4096; jz 3f",
            ".irp r,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31; vmovdqu64 [r12], zmm\\r; add r12, 64; .endr",
            ".irp r,0,1,2,3,4,5,6,7; kmovw [r12], k\\r; add r12, 8; .endr",
            "3:",
            clear = sym clear, avx = const cfg!(target_feature = "avx2") as u8, in("rdi") cpu, in("r13") cpu, inout("r12") left.as_mut_ptr() => _, clobber_abi("sysv64"))
    };
    assert_eq!(left.iter().position(|&x| x != 0), None);
}

/// A run of the assembly ends with x18 cleared.
#[test]
#[cfg(all(target_arch = "aarch64", target_os = "linux", not(any(feature = "fixed-x18", miri))))]
#[allow(unsafe_code)]
fn x18() {
    extern "C" fn run(m: &mut Memory) {
        unsafe { core::arch::asm!("mov x18, -1", out("x18") _) };
        Field::choose(521, Cpu::detect()).run(&[END | 1 << 8], m, &[], (&[], &[]), &mut []);
    }
    let w = &mut Work::new();
    let left: u64;
    unsafe {
        core::arch::asm!("bl {0}", "mov x0, x18", sym run, inout("x0") &raw mut w.p.m => left, out("x18") _, clobber_abi("C"))
    };
    assert_eq!(left, 0);
}

/// burn clears 16 KiB below its caller.
#[test]
#[cfg(not(any(debug_assertions, miri)))]
#[allow(unsafe_code)]
fn burnt() {
    #[inline(never)]
    fn paint() {
        core::hint::black_box(&mut [1u8; 1 << 15]);
    }
    let here = 0u8;
    paint();
    crate::system::burn();
    let zeros = (0..1 << 15)
        .filter(|&i| unsafe { core::ptr::read_volatile(core::hint::black_box(&raw const here).wrapping_sub(i)) } == 0)
        .count();
    assert!((16384..20480).contains(&zeros), "{zeros}");
}

/// Batches of claims keep within the stack that lib.rs names, also where they end in single checks.
#[cfg(not(any(debug_assertions, miri)))]
#[allow(unsafe_code)]
fn batch_stack<const L: usize>(c: Curve<L>) {
    #[inline(never)]
    fn paint() {
        core::hint::black_box(&mut [1u8; 1 << 17]);
    }
    let w = &mut Box::new(Work::new());
    let (e, room) = (c.extend(vec![0; public::EXTRA_WORDS].leak(), w).unwrap(), &mut vec![0; public::ROOM_WORDS]);
    let number = |a: usize, r: usize| core::array::from_fn(|i| [0, a as u8, r as u8, 0][i.min(3)]);
    let mut point = |a, r| c.public_key(w, &Secret(number(a, r))).unwrap();
    let h = core::array::from_fn(|i| (i == L - 1) as u8);
    let claims: Vec<_> =
        (2..172).map(|i| public::Claim { key: point(i / 2, 0), r: point(0, i / 2), s: number(i / 2, i / 2), h }).collect();
    let here = 0u8;
    for (claims, step) in [(&claims[..2], 1), (&claims[..], 2), (&claims[..], 1)] {
        let claims: Vec<_> = claims.iter().step_by(step).copied().collect(); // with step 1, equal teeth meet
        let random: Vec<_> = (0..claims.len()).map(|i| [i as u8; 16]).collect();
        paint();
        e.check_claims(w, room, &claims, &random).unwrap();
        let used = (0..1 << 16)
            .rfind(|&i| unsafe { core::ptr::read_volatile(core::hint::black_box(&raw const here).wrapping_sub(i)) } != 1)
            .unwrap();
        assert!(used < 26 * 1024, "{used}");
    }
}

#[test]
#[cfg(not(any(debug_assertions, miri)))]
fn batch_stacks() {
    each::<48>(batch_stack);
    each::<66>(batch_stack);
}

/// The inversion keeps its limbs on the stack under the alternating-bit mask: those of 0 are the mask itself.
#[test]
#[cfg(not(any(debug_assertions, miri)))]
#[allow(unsafe_code)]
fn veiled() {
    let (c, here) = (Parameters::new(521, Cpu(0), 0), 0u64);
    crate::system::burn();
    core::hint::black_box(core::hint::black_box(inverse as fn(&Words, &[u64], usize, usize, bool) -> Words)(
        &[0; 9],
        &c.constants[SLOT * N..],
        c.field.limbs,
        c.field.passes,
        false,
    ));
    let veils = (0..2048)
        .filter(|&i| unsafe { core::ptr::read_volatile(core::hint::black_box(&raw const here).wrapping_sub(i)) } == !0 / 3)
        .count();
    assert!(veils >= 9, "{veils}");
}

/// write_once comes to the last place second: put beyond the memory, it stops the call after one entry and a half.
#[test]
fn both_ends() {
    let (c, m, mut tables) = (Parameters::new(384, Cpu(0), 0), Memory([1; MEMORY]), vec![0; 32 * 12]);
    let made = (MEMORY - FIELD_AT) / 6 - 63;
    let write = std::panic::AssertUnwindSafe(|| c.field.write_once(&m, &c.shapes[ONCE], &mut tables, made));
    assert!(std::panic::catch_unwind(write).is_err());
    assert_eq!(tables.iter().sum::<u64>(), 18);
}

/// So does kept_table: if a table of 32 entries is laid out for 16, n of entry i lies on x of entry i + 16, and the later
/// write stays.
#[test]
fn both_ends_kept() {
    let (w, [.., x, y]) = (&mut Work::new(), PARAMETERS[0]);
    let mut c = P384::with(vec![0; CURVE_WORDS].leak(), w, Cpu(0), COMB_START).unwrap();
    let mut comb = |c: &P384| {
        let mut tables = vec![0; PEER_WORDS];
        c.comb_of(&mut w.p, SECRET, &mut tables, [x, y], &[7; 32], true).unwrap();
        tables
    };
    let whole = comb(&c);
    c.c.shapes[SECRET].at[1] /= 2;
    assert_eq!(comb(&c)[16 * 6..32 * 6], [&whole[16 * 6..24 * 6], &whole[40 * 6..48 * 6]].concat());
}

#[cfg(all(any(target_arch = "x86_64", target_arch = "aarch64"), target_os = "linux", target_env = "gnu", not(miri)))]
#[allow(unsafe_code)]
#[path = "steps.rs"]
mod steps;

/// If x has the low bits of the modulus, f is x after one step and stays so, and d is the start: any number below 27
/// times the modulus, more than d can reach in a whole inversion, comes out divided by ±64.
#[test]
fn large_start() {
    let mut state = 3;
    for (bits, q) in [(384, P), (384, N), (521, P), (521, N)] {
        let c = Parameters::new(bits, Cpu(0), 0);
        let mut slots = c.constants[SLOT * q..][..4 * SLOT].to_vec();
        let m = number(&slots, 0);
        let (x, sixty_four) = (sub(&m, &[0, 0, 0, 0, 1 << 44, 0, 0, 0, 0]).0, [64, 0, 0, 0, 0, 0, 0, 0, 0]);
        for times_m in 0..27 {
            let r = edgy(&mut state, &m);
            let start = (0..times_m).fold(r, |sum, _| add(&sum, &m));
            for i in 0..9 {
                let (low, high) = (start[60 * i / 64], start[60 * i / 64 + 1]);
                slots[3 * SLOT + i] = (low >> (60 * i % 64) | high << 1 << (63 - 60 * i % 64)) << 4 >> 4;
            }
            let z = inverse(&x, &slots, c.field.limbs, 1, false);
            let got = times(&z, &sixty_four, &m);
            assert!(sub(&z, &m).1 == 1 && (got == r || plus(&got, &r, &m) == [0; 9]));
        }
    }
}

/// What only other targets run: the signs of entries for AArch64, and the stand-ins for carries.
#[test]
fn other_targets() {
    use crate::{neon::*, other, words::Entry};
    let edges = [0, 1, 2, 1 << 31, !0 >> 32, 1 << 32, 1 << 63, !0 << 32, !1, !0];
    for (x, y) in edges.iter().flat_map(|&x| edges.map(|y| (x, y))) {
        let z = x ^ y << 1;
        assert_eq!([other::opaque(z), other::ASSEMBLY as u64, other::enter(z)], [z, 0, 1]);
        let halves = (z as u32).wrapping_neg() as u64 | (((z >> 32) as u32).wrapping_neg() as u64) << 32;
        assert_eq!([Pairs::negate(&[z], 0), Pairs::negate(&[z], !0)], [[z], [halves]]);
        assert_eq!([Singles::negate(&[z], 0), Singles::negate(&[z], !0)], [[z], [z.wrapping_neg()]]);
        assert_eq!([Pairs::canonical(&[z]), Singles::canonical(&[z])], [[z]; 2]);
        for carry in [false, true] {
            let [mut up, mut down] = [carry as u64; 2];
            let ((sum, over), (difference, under)) = (x.overflowing_add(y), x.overflowing_sub(y));
            let ((sum, again), (difference, further)) = (sum.overflowing_add(up), difference.overflowing_sub(down));
            assert_eq!((other::adc(x, y, &mut up), up), (sum, (over | again) as u64));
            assert_eq!((other::sbb(x, y, &mut down), down), (difference, (under | further) as u64));
        }
    }
}

#[path = "compares.rs"]
mod compares;
