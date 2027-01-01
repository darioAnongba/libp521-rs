//! The portable machine, and the tables of all fields that keep an element in L consecutive words.
use crate::fastp::arch::{clear_registers, enter, leave, opaque};
use crate::fastp::machine::*;
use crate::fastp::modulus::{self as w, Words, array, number, put};
use crate::fastp::system::{burn, wipe};
use crate::fastp::{p384::P384, p521::P521};

pub trait Entry<const L: usize> {
    fn negate(a: &[u64; L], mask: u64) -> [u64; L]; // −a if mask is all ones
    fn canonical(a: &[u64; L]) -> [u64; L]; // the form kept in a table
}

pub trait Element<const L: usize>: Entry<L> {
    fn mul(a: &[u64; L], b: &[u64; L]) -> [u64; L];
    fn sqr(a: &[u64; L]) -> [u64; L];
    fn add(a: &[u64; L], b: &[u64; L]) -> [u64; L];
    fn sub(a: &[u64; L], b: &[u64; L]) -> [u64; L];
    fn set(w: &Words) -> [u64; L];
    fn get(a: &[u64; L]) -> Words;
}

/// Sets d[i] = f(a[i], b[i], m), where b moves by step words. Only SET reads m. f is compiled into the loop.
#[inline(never)]
fn each<const L: usize>(
    m: &mut Memory,
    d: usize,
    a: usize,
    b: usize,
    step: usize,
    n: usize,
    f: impl Fn(&[u64; L], &[u64; L], &[u64]) -> [u64; L],
) {
    for i in 0..n {
        let z = f(element(&m.0, a + L * i), element(&m.0, b + step * i), &m.0);
        put(&mut m.0, d + L * i, &z);
    }
}

fn check(ok: u64, a: &Words, m: &Words) -> u64 {
    ok & opaque(w::in_range(a, m).wrapping_neg())
}

fn store(out: &mut [u8], a: &Words, ok: u64) {
    for i in 0..out.len() {
        out[out.len() - 1 - i] = (a[i / 8] >> (i % 8 * 8) & ok) as u8;
    }
}

/// Returns the entry of t that the digit names, and reads all of t. The entries lie in groups of four: limb j of entry
/// i of a group is its word 4j + i.
fn scan<const L: usize>(t: &[u64], digit: u64) -> [u64; L] {
    let (mut sum, index) = ([[0; 2]; L], digit >> 1);
    for i in 0..t.len() / (4 * L) {
        let group = &t[4 * L * i..][..4 * L];
        let mask: [u64; 4] =
            array(|k| opaque(((index ^ (4 * i + k) as u64).wrapping_sub(1) >> 63).wrapping_neg()));
        for j in 0..2 * L {
            let (i, k) = (j / 2, j % 2);
            sum[i][k] |= group[4 * i + k] & mask[k] | group[4 * i + 2 + k] & mask[2 + k];
        }
    }
    array(|i| sum[i][0] | sum[i][1])
}

fn flip<E: Entry<L>, const L: usize>(z: &[u64; L], digit: u64) -> [u64; L] {
    E::negate(z, opaque((digit & 1).wrapping_neg()))
}

/// Is plane_double of formulas.rs, n times.
fn twice<E: Element<L>, const L: usize>(m: &mut Memory, at: usize, n: usize) {
    #[inline(never)]
    fn call<T>(f: impl Fn(&T, &T) -> T, x: &T, y: &T) -> T {
        f(x, y)
    }
    let (mul, sqr) = (
        |x: &_, y: &_| call(|x, y| E::mul(x, y), x, y),
        |x: &_| call(|x, _| E::sqr(x), x, x),
    );
    let get = |i: usize| *element(&m.0, at + L * i);
    let (mut s, mut eta, mut t, mut h) = (get(0), get(1), get(2), get(3));
    for _ in 0..n {
        let w = E::sub(&h, &s);
        let e = E::sub(&w, &t);
        let (tt, g, ww, ee) = (sqr(&t), mul(&s, &e), sqr(&w), sqr(&e));
        let f = E::sub(&g, &ww);
        s = mul(&ee, &g);
        h = mul(&tt, &f);
        t = sqr(&f);
        eta = mul(&eta, &f);
    }
    let state = [s, eta, t, h];
    for i in 0..4 {
        put(&mut m.0, at + L * i, &state[i]);
    }
}

/// Runs a program. It returns whether the checks passed, and whether there is something to clear.
#[inline(never)]
fn steps<E: Element<L>, const L: usize>(
    program: &[u64],
    m: &mut Memory,
    tables: &[u64],
    input: (&[u8], &[u8]),
    out: &mut [u8],
) -> (bool, bool) {
    // The codes are compared as fourth powers. These lie too far apart for a table of jumps, see run384.
    macro_rules! apart {
        ($($code:ident)*) => { $(const $code: Code = crate::fastp::machine::$code.pow(4);)* };
    }
    apart!(END CHECK LOAD STORE WADD REDUCE WMUL INVERT DIGITS SET GET MUL MULBY SQR ADD SUB MOV FILL SCAN REPEAT NEXT TWICE);
    let (mut pc, mut start, mut turns, mut ok) = (0, 0, 0, !0);
    loop {
        let op = program[pc];
        let [n, d, a, b] = [
            (op >> 8 & 255) as usize,
            (op >> 16 & 65535) as usize,
            (op >> 32 & 65535) as usize,
            (op >> 48) as usize,
        ];
        pc += 1;
        // Numbers are read in place and results wiped: the prefetcher of Granite Rapids follows copies in this frame.
        match opaque((op & 255).pow(4)) {
            END => return (!ok & 1 == 0, n == 1),
            CHECK => ok = check(ok, element(&m.0, a), element(&m.0, b)),
            LOAD => {
                let mut z = w::from_bytes(&(if a == 0 { input.0 } else { input.1 })[b..b + n]);
                put(&mut m.0, d, &z);
                wipe(&mut z);
            }
            STORE => store(&mut out[d..d + n], element(&m.0, a), ok),
            WADD => {
                let mut z = w::add(element(&m.0, a), element(&m.0, b));
                put(&mut m.0, d, &z);
                wipe(&mut z);
            }
            REDUCE => {
                let mut z = w::reduce(element(&m.0, a), element(&m.0, b));
                put(&mut m.0, d, &z);
                wipe(&mut z);
            }
            WMUL => {
                let mut z = w::mul(element(&m.0, d), element(&m.0, a), &m.0[b..], n);
                put(&mut m.0, d, &z);
                wipe(&mut z);
            }
            INVERT => {
                let mut z = w::inverse(element(&m.0, a), &m.0[b..], n & 15, d >> 11, n >> 4 == 1);
                put(&mut m.0, d & 2047, &z);
                wipe(&mut z);
            }
            DIGITS => digits(m, d, &m.number(a), n, b & 255, b >> 8),
            SET => each(m, d, d, d, 0, 1, |_, _, m| E::set(&number(m, a))),
            GET => m.set_number(d, E::get(element(&m.0, a))),
            code @ (MUL | MULBY) => {
                each(m, d, a, b, if code == MUL { L } else { 0 }, n, |x, y, _| {
                    E::mul(x, y)
                })
            }
            SQR => each(m, d, a, a, L, n, |x, _, _| E::sqr(x)),
            ADD => each(m, d, a, b, L, n, |x, y, _| E::add(x, y)),
            SUB => each(m, d, a, b, L, n, |x, y, _| E::sub(x, y)),
            MOV => each::<L>(m, d, a, a, L, n, |x, _, _| *x),
            FILL => each::<L>(m, d, d, a + b * turns, 0, n, |_, y, _| *y),
            SCAN => {
                let (t, size) = (
                    &tables[program[pc] as u32 as usize..],
                    (program[pc] >> 32) as usize,
                );
                pc += 1;
                for i in 0..n {
                    let digit = m.digit(b + i);
                    put(&mut m.0, d + L * i, &scan::<L>(&t[..L * size], digit));
                    put(
                        &mut m.0,
                        a + L * i,
                        &flip::<E, L>(&scan(&t[L * size..2 * L * size], digit), digit),
                    );
                }
            }
            TWICE => twice::<E, L>(m, d + 4 * L, n),
            REPEAT => (start, turns) = (pc, n - 1),
            NEXT if turns > 0 => (pc, turns) = (start, turns - 1),
            NEXT => {}
            _ => unreachable!(),
        }
    }
}

pub(crate) fn run<E: Element<L>, const L: usize>(
    program: &[u64],
    m: &mut Memory,
    tables: &[u64],
    input: (&[u8], &[u8]),
    out: &mut [u8],
) -> bool {
    let was = enter(m.0[CPU]);
    let (passed, clear) = steps::<E, L>(program, m, tables, input, out);
    if clear {
        clear_registers(m.0[CPU]);
        wipe(&mut m.0[..FIELD_AT]);
        burn();
    }
    leave(was);
    passed
}

// Without parameters, so that the machines and the clearing are compiled in this crate, and no other crate names their
// parts: rustc calls what is exported through a table, and a call by address may be mispredicted with a key as argument.
#[inline(never)]
pub fn run384(
    program: &[u64],
    m: &mut Memory,
    tables: &[u64],
    input: (&[u8], &[u8]),
    out: &mut [u8],
) -> bool {
    run::<P384, 6>(program, m, tables, input, out)
}

#[inline(never)]
pub fn run521(
    program: &[u64],
    m: &mut Memory,
    tables: &[u64],
    input: (&[u8], &[u8]),
    out: &mut [u8],
) -> bool {
    run::<P521, 9>(program, m, tables, input, out)
}

/// Lays public entries out one after the other, and secret ones as all x, then all n, each as scan reads them.
pub fn table<E: Entry<L>, const L: usize>(
    m: &Memory,
    x: Run,
    n: Run,
    t: &mut [u64],
    first: usize,
    size: usize,
    secret: bool,
) {
    for i in 0..2 * x.n {
        let (at, half) = (first + i / 2, i % 2 * L);
        let z = E::canonical(element(&m.0, FIELD_AT + L * ([x, n][i % 2].at + i / 2)));
        for j in 0..L {
            t[if secret {
                half * size + at / 4 * 4 * L + 4 * j + at % 4
            } else {
                2 * L * at + half + j
            }] = z[j];
        }
    }
}

pub fn pick<E: Entry<L>, const L: usize>(
    m: &mut Memory,
    x: Run,
    n: Run,
    t: &[u64],
    size: usize,
    digit: usize,
) {
    for i in 0..x.n {
        let digit = m.digit(digit + i);
        let e = entry::<L>(t, size, digit);
        put(&mut m.0, FIELD_AT + L * (x.at + i), e.0);
        put(
            &mut m.0,
            FIELD_AT + L * (n.at + i),
            &flip::<E, L>(e.1, digit),
        );
    }
}
