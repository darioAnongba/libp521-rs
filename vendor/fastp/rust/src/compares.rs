//! Comparisons look at all bits: each is tried on values that differ from its threshold in one bit, every bit in turn
//! (tests/compare_test.c).
use super::*;

both!(instructions);

fn op(code: Code, n: usize, d: usize, a: usize, b: usize) -> u64 {
    code | (n << 8 | d << 16 | a << 32 | b << 48) as u64
}

fn instructions<const L: usize>(c: Curve<L>) {
    let (f, w) = (c.c.field, &mut Work::new());
    let m = c.c.memory(&mut w.p);
    let (t0, t1, t2, t3, at) = (SLOT * T0, SLOT * T1, SLOT * T2, SLOT * T3, |i: usize| FIELD_AT + i * f.unit);
    let run = |m: &mut Memory, ops: &[u64]| f.run(&[ops, &[END]].concat(), m, &[], (&[], &[]), &mut []);
    for (q, i) in (0..575).flat_map(|i| [(P, i), (N, i)]) {
        let (bit, below, check) = (power(i), sub(&m.slot(q), &power(i)).0, |a: usize| op(CHECK, 0, 0, a, SLOT * q));
        m.set_slot(T0, add(&m.slot(q), &bit));
        m.set_slot(T1, bit);
        assert!(!run(m, &[check(t0)]) && run(m, &[check(t1)]) == (i < f.bits), "{i}");
        if i >= f.bits {
            continue;
        }
        m.set_slot(T2, below);
        assert!(run(m, &[check(t2), op(REDUCE, 0, t0, t0, SLOT * q), op(REDUCE, 0, t3, t2, SLOT * q)]), "{i}");
        assert_eq!([m.slot(T0), m.slot(T3)], [bit, below]);
        for a in [t1, t2] {
            let invert = |public: usize, d: usize| op(INVERT, f.limbs | public << 4, d | f.passes << 11, a, SLOT * q);
            run(m, &[invert(1, t0), invert(0, t3)]); // on its way g has one bit, or none below it
            assert_eq!(m.slot(T0), m.slot(T3), "{i}");
        }
        if q == P {
            run(m, &[op(SET, 1, at(0), t2, 0), op(SET, 1, at(8), t1, 0)]);
            for want in [below, [0; 9], bit] {
                run(m, &[op(GET, 1, t3, at(0), 0), op(ADD, 1, at(0), at(0), at(8))]);
                assert_eq!(m.slot(T3), want);
            }
        }
    }
}

/// Of a long digest the first bytes count.
#[cfg(target_pointer_width = "64")]
fn lengths<const L: usize>(c: Curve<L>) {
    let (w, d, mut long) = (&mut Work::new(), Secret([1; L]), vec![0; 1 << 32]); // only its first page is touched
    let (q, rs) = (c.public_key(w, &d).unwrap(), c.sign(w, &d, &d, &[1; L]).unwrap());
    long[..L].fill(1);
    for digest in (7..=32).map(|i| &long[..1 << i]) {
        assert!(c.sign(w, &d, &d, digest) == Ok(rs) && c.verify(w, &q, digest, &rs).is_ok());
    }
}

#[test]
#[ignore = "needs 4 GiB of address space: make check-rust"]
#[cfg(target_pointer_width = "64")]
fn long_digests() {
    each::<48>(lengths);
    each::<66>(lengths);
}

/// Returns the programs that a verification runs and its result, if each program only sets T2 and T3: to x in the place
/// named, and else to 0 or 1, which lead to that place. SCALARS sets T0 to r.
fn follow<const L: usize>(place: (usize, usize), x: Words, r: Words, point: [Words; 2]) -> (String, bool) {
    let (mut k, mut start, mut programs) = (Parameters::new([384, 521][L / 66], Cpu(0), 0), [0; PROGRAMS + 1], Vec::new());
    put(&mut k.constants, SLOT * HALF, &x);
    put(&mut k.constants, SLOT * RR, &r);
    for i in 0..PROGRAMS {
        let set = |d: usize, a: usize| op(WADD, i, SLOT * d, SLOT * if place == (i, d) { HALF } else { a }, SLOT * ZERO);
        start[i] = programs.len();
        programs.extend([set(T2, if i == COMPARE || i == ONCE_KEY { ONE } else { ZERO }), set(T3, ZERO)]);
        programs.extend(if i == SCALARS { vec![set(T0, RR), END] } else { vec![END] });
    }
    let tables = vec![0; KEY_WORDS];
    let c = Curve::<L> { public: &tables, ..Curve::without_base(k, &programs, start, 0) };
    let point = Point(point.map(|x| core::array::from_fn(|i| (x[(L - 1 - i) / 8] >> ((L - 1 - i) % 8 * 8)) as u8)));
    let (w, rs) = (&mut Work::new(), Signature([[0; L]; 2]));
    RECORD.set((true, String::new(), 0));
    let result = if place.0 == PREPARED_SUM {
        c.verify_prepared(
            w,
            &Key(Comb { words: &tables[..], start: 0, field: c.c.field.kind, method: c.c.method >> 8 }, point),
            &[],
            &rs,
        )
    } else {
        c.verify(w, &point, &[], &rs)
    };
    (RECORD.take().1, result.is_ok())
}

fn decisions<const L: usize>() {
    let ([p, ..], bits, zero, one) = (PARAMETERS[L / 66], [384, 521][L / 66], [0; 9], power(0));
    let ends = [(COMPARE, T3), (COMPARE, T2), (PREPARED_SUM, T3), (ON_CURVE, T3)];
    for place in ends.into_iter().chain([(ONCE_BOTH_SUM, T3), (ONCE_KEY, T2), (ONCE_G_SUM, T3), (ONCE_G_SUM, T2)]) {
        let [if_zero, if_not] = [zero, sub(&p, &one).0].map(|x| follow::<L>(place, x, one, [zero; 2]));
        assert!(if_zero != if_not && (0..bits).all(|i| follow::<L>(place, power(i), one, [zero; 2]) == if_not), "{place:?}");
    }
    // x, y and r are below p.
    let above = (0..8 * L).map(|i| (add(&p, &power(i)), false));
    for (x, ok) in (0..bits).map(|i| (sub(&p, &power(i)).0, true)).chain(above).chain([(p, false)]) {
        let fits = sub(&x, &power(8 * L)).1 == 1;
        assert_eq!(follow::<L>((0, 0), zero, x, [zero; 2]).1, ok, "r = {x:x?}");
        assert!(!fits || [[x, zero], [zero, x]].iter().all(|&point| follow::<L>((0, 0), zero, one, point).1 == ok), "{x:x?}");
    }
}

#[test]
fn decisions_look_at_all_bits() {
    decisions::<48>();
    decisions::<66>();
}

#[test]
fn sizes_and_kinds() {
    use Kind::*;
    let (words, bytes) = (vec![0; 1 << 20], vec![0; 2 << 20]);
    let kinds = [
        P384, P521, Mulx384, Mulx521, Ifma384, Ifma521, Avx2384, Avx2521, Neon384, Neon521, Sve384, Sve521, Narrow384, Narrow521,
        Words384,
    ];
    let mut c = Curve::<48>::without_base(Parameters::new(384, Cpu(0), 0), &[], [0; PROGRAMS + 1], 0);
    for (own, field) in kinds.iter().flat_map(|&x| kinds.map(|y| (x, y))) {
        c.c.field.kind = own;
        assert_eq!(c.tables(&Comb { words: &words, start: 0, field, method: c.c.method >> 8 }, KEY_WORDS).is_ok(), own == field);
    }
    for i in 0..=20 {
        let comb = Comb { words: &words[..1 << i], start: 0, field: Words384, method: c.c.method >> 8 };
        assert_eq!([aligned(comb.words, KEY_WORDS).is_ok(), c.tables(&comb, KEY_WORDS).is_ok()], [1 << i >= KEY_WORDS; 2]);
        assert!(Point::<48>::try_from(&bytes[..96 + (1 << i)]).is_err());
    }
}
