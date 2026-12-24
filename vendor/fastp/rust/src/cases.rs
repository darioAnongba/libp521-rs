//! Calls for make check-cosim: rustc's code and the Lean translation run them on the same words x, and have to write
//! the same words to out, or both panic. This file is translated with the crate.
use super::*;
use crate::arch::{adc, opaque, sbb};
use crate::words::{Element, Entry};
use crate::{neon::*, p384, p521};

fn bytes<const N: usize>(x: &[u64], at: usize) -> [u8; N] {
    let mut b = [0; N];
    for i in 0..N {
        b[i] = (x[at + i / 8] >> (i % 8 * 8)) as u8;
    }
    b
}

fn put_bytes(out: &mut [u64], at: usize, b: &[u8]) {
    for i in 0..b.len() {
        out[at + i / 8] |= (b[i] as u64) << (i % 8 * 8);
    }
}

fn hash(w: &[u64]) -> u64 {
    let mut h = 0u64;
    for i in 0..w.len().div_ceil(64) {
        let part = &w[64 * i..w.len().min(64 * i + 64)]; // the translation has lists
        for j in 0..part.len() {
            h = (h ^ part[j]).wrapping_mul(0x100000001b3).wrapping_add(1);
        }
    }
    h
}

/// The fields, whatever the target offers.
fn field(kind: u64) -> Field {
    let (kind, unit, entry, least, last, bits) = match kind {
        0 => (Kind::P384, 6, 12, 4, TWICE, 384),
        1 => (Kind::P521, 9, 18, 4, TWICE, 521),
        2 => (Kind::Mulx384, 6, 12, 4, STEP, 384),
        3 => (Kind::Mulx521, 12, 18, 4, STEP, 521),
        4 => (Kind::Ifma384, 1, 16, 8, CHORDBY, 384),
        5 => (Kind::Ifma521, 1, 22, 8, CHORDBY, 521),
        6 => (Kind::Avx2384, 1, 16, 4, STEP, 384),
        7 => (Kind::Avx2521, 1, 18, 4, STEP, 521),
        8 => (Kind::Neon384, 8, 16, 8, LESS, 384),
        9 => (Kind::Neon521, 9, 18, 8, MINUS, 521),
        10 => (Kind::Sve384, 8, 16, 8, LESS, 384),
        11 => (Kind::Sve521, 9, 18, 8, MINUS, 521),
        _ => (Kind::Words384, 6, 12, 8, STEP, 384),
    };
    Field { kind, unit, entry, least, last, ..Field::choose(bits, Cpu(0)) }
}

/// Memory made from 64 words of x, under a mask.
fn memory(x: &[u64], at: usize, mask: u64) -> Memory {
    let mut m = Memory([0; MEMORY]);
    let part = &x[at..at + 64];
    for i in 0..MEMORY / 72 {
        let w: [u64; 72] = array(|j| part[(i + j) % 64].wrapping_mul(2 * i as u64 + 1) & mask);
        put(&mut m.0, 72 * i, &w);
    }
    m
}

fn carries(x: &[u64], out: &mut [u64]) {
    let (mut c, mut b) = (x[2] & 1, x[2] & 1);
    out[0] = adc(x[0], x[1], &mut c);
    out[1] = sbb(x[0], x[1], &mut b);
    out[2] = c;
    out[3] = b;
    out[4] = opaque(x[0]);
    let (mut c, mut b) = (x[2] & 1, x[2] & 1);
    out[5] = crate::other::adc(x[0], x[1], &mut c);
    out[6] = crate::other::sbb(x[0], x[1], &mut b);
    out[7] = 2 * c + b;
}

fn plain(x: &[u64], out: &mut [u64]) {
    let (a, b) = (number(x, 0), number(x, 9));
    let (d, borrow) = sub(&a, &b);
    put(out, 0, &add(&a, &b));
    put(out, 9, &d);
    put(out, 18, &reduce(&a, &b));
    put(out, 27, &[borrow, in_range(&a, &b), differs(&a, b[0]), is_zero(&a) as u64]);
    put(out, 31, &shift_right(a, 1 + x[18] as usize % 63));
    put(out, 40, &power_of_two(x[19] as usize % 70, &b));
}

fn strings(x: &[u64], out: &mut [u64]) {
    let b: [u8; 80] = bytes(x, 1);
    let n = x[0] as usize % 81;
    out[0] = word(&b[..n % 9]);
    out[1] = seed_word(&bytes(x, 1), n % 4);
    put(out, 2, &hex(&b[..n]));
    out[11] = Point::<33>::try_from(&b[..n]).is_ok() as u64;
    if let Ok(s) = Signature::<33>::try_from(&b[..66]) {
        put_bytes(out, 12, s.as_ref());
    }
    put(out, 21, &from_bytes(&b[..n]));
}

/// The four slots of p or n, as new_modulus fills them.
fn modulus(which: u64, slots: &mut [u64; 40]) -> Field {
    let f = field(which % 2);
    let scale = if which & 2 == 0 { 0 } else { 64 * f.bits.div_ceil(64) - 1 };
    new_modulus(slots, PARAMETERS[f.bits / 521][(which / 2 % 2) as usize], scale, f.limbs);
    f
}

/// x[1..] holds four slots, as new_modulus fills them, or any words.
fn modular(x: &[u64], out: &mut [u64]) {
    let (f, slots) = (field(x[0] % 2), &x[1..41]);
    let (a, b) = (number(x, 41), number(x, 50));
    put(out, 0, &mul(&a, &b, slots, f.bits.div_ceil(64)));
    put(out, 9, &inverse(&a, slots, f.limbs, f.passes - (x[59] % 3) as usize, x[59] & 4 != 0));
}

fn element_op<E: Element<L>, const L: usize>(x: &[u64], out: &mut [u64]) {
    let (a, b) = (element::<L>(x, 1), element::<L>(x, 10));
    match x[0] % 8 {
        0 => put(out, 0, &E::mul(a, b)),
        1 => put(out, 0, &E::sqr(a)),
        2 => put(out, 0, &E::add(a, b)),
        3 => put(out, 0, &E::sub(a, b)),
        4 => put(out, 0, &E::set(&number(x, 1))),
        5 => put(out, 0, &E::get(a)),
        6 => put(out, 0, &E::negate(a, (x[19] & 1).wrapping_neg())),
        _ => put(out, 0, &E::canonical(a)),
    }
}

fn pairs(x: &[u64], out: &mut [u64]) {
    put(out, 0, &Pairs::negate(element::<8>(x, 0), (x[9] & 1).wrapping_neg()));
    put(out, 8, &Pairs::canonical(element::<9>(x, 0)));
    put(out, 17, &Singles::negate(element::<8>(x, 0), (x[9] & 1).wrapping_neg()));
    put(out, 25, &Singles::canonical(element::<9>(x, 0)));
}

fn digit_case(x: &[u64], out: &mut [u64]) {
    let mut m = Memory([x[14]; MEMORY]);
    digits(&mut m, x[0] as usize, &number(x, 5), x[1] as usize, x[2] as usize, x[3] as usize);
    put(out, 0, &m.0[DIGITS_AT..DIGITS_AT + 64]);
    out[64] = m.digit(x[4] as usize % 256);
}

fn layouts(x: &[u64], out: &mut [u64]) {
    let (f, n) = (field(x[0]), x[1] as usize);
    let mut m = memory(x, 8, x[2]);
    let (a, b, size) = (run(x[3] as usize, n), run(x[4] as usize, n), x[5] as usize);
    f.table(&m, a, b, out, x[6] as usize, size, x[7] & 1 == 1);
    f.pick(&mut m, a, b, &out[..], size, (x[7] >> 1) as usize);
    out[399] = hash(&m.0);
}

/// A program of x[0] words from x[80] on, on the constants of the curve.
fn machine(x: &[u64], out: &mut [u64]) {
    let f = field(x[1] % 2);
    let mut m = memory(x, 8, x[2]);
    let mut slots = [0; 40];
    put(&mut slots, 0, &x[120..160]);
    put(&mut m.0, 0, &slots);
    let (a, b): ([u8; 72], [u8; 72]) = (bytes(x, 8), bytes(x, 17));
    let mut o = [7; 144];
    out[0] = f.run(&x[80..80 + x[0] as usize], &mut m, &x[160..], (&a, &b), &mut o) as u64;
    put_bytes(out, 1, &o);
    out[19] = hash(&m.0[..FIELD_AT]);
    out[20] = hash(&m.0[FIELD_AT..]);
}

fn shape_words(s: &Shape, out: &mut [u64], at: usize) {
    let flags = s.secret as usize + 2 * s.once as usize;
    let all = [s.columns, s.teeth, s.count, flags, s.offset, s.rows(), s.first(1)];
    for i in 0..7 {
        out[at + i] = all[i] as u64;
    }
    for i in 0..18 {
        out[at + 7 + i] = s.at[i] as u64;
    }
}

fn parameters(x: &[u64], out: &mut [u64]) {
    let c = Parameters::new(if x[0] & 1 == 0 { 384 } else { 521 }, Cpu(x[1] as u32 & 16383), 0);
    put(out, 0, &c.constants);
    put(out, 170, &c.b);
    for i in 0..4 {
        shape_words(&c.shapes[i], out, 180 + 25 * i);
    }
}

fn choice(x: &[u64], out: &mut [u64]) {
    let cpu = Cpu(x[1] as u32);
    let f = Field::choose(if x[0] & 1 == 0 { 384 } else { 521 }, cpu);
    put(out, 0, &[f.unit as u64, f.entry as u64, f.least as u64, f.last, f.bits as u64, f.limbs as u64, f.passes as u64]);
    put(out, 7, &[cpu.only(x[2] as u32).0 as u64, cpu.prefer(x[2] as u32).0 as u64, (f.kind == field(x[3] % 13).kind) as u64]);
}

/// The programs for each field.
fn programs(x: &[u64], out: &mut [u64]) {
    let (f, mut k, mut w) = (field(x[0]), [0; SLOT * CONSTANTS], Work::new());
    let n = PARAMETERS[f.bits / 521][1];
    let public = Shape::new(&f, 0, PUBLIC, &n, &mut k);
    let secret = Shape::new(&f, 0, SECRET, &n, &mut k);
    let once = Shape::new(&f, 0, ONCE, &n, &mut k);
    let shapes = [public, secret, once, Shape { sides: 1, join: FROM_START, ..public }];
    let c = Parameters { field: f, method: 0, shapes, constants: k, b: [0; 9] };
    w.p.open(f, false);
    let (start, made, _) = w.p.write_programs(&c, &mut out[PROGRAMS + 2..]);
    for i in 0..PROGRAMS + 1 {
        out[i] = start[i] as u64;
    }
    out[PROGRAMS + 1] = made as u64;
}

struct Words2<const N: usize> {
    w: [u64; N],
}
impl<const N: usize> AsMut<[u64]> for Words2<N> {
    fn as_mut(&mut self) -> &mut [u64] {
        &mut self.w
    }
}
impl<const N: usize> AsRef<[u64]> for Words2<N> {
    fn as_ref(&self) -> &[u64] {
        &self.w
    }
}

fn or<T>(x: Result<T, Error>, other: T, flags: &mut u64, bit: u64) -> T {
    match x {
        Ok(x) => {
            *flags |= bit;
            x
        }
        Err(_) => other,
    }
}

fn with_key<const L: usize>(c: &Curve<L>, w: &mut Work, q: &Point<L>, digest: &[u8], rs: &Signature<L>, out: &mut [u64]) {
    if let Ok(mut key) = c.prepare_key(w, Words2 { w: [0; KEY_WORDS] }, q) {
        out[0] |= 16 + 32 * c.verify_prepared(w, &key, digest, rs).is_ok() as u64;
        out[45] = hash(&key.0.words.w[key.0.start..key.0.start + KEY_WORDS - 7]);
        key.0.field = Kind::Neon384;
        out[0] |= 256 * c.verify_prepared(w, &key, digest, rs).is_ok() as u64;
    }
}

fn with_peer<const L: usize>(
    c: &Curve<L>,
    w: &mut Work,
    q: &Point<L>,
    k: &Secret<L>,
    seed: &Seed,
    x: &mut Secret<L>,
    out: &mut [u64],
) {
    if let Ok(mut peer) = c.prepare_peer(w, Words2 { w: [0; PEER_WORDS] }, q, seed) {
        out[0] |= 64 + 128 * c.ecdh_prepared(w, x, k, &peer).is_ok() as u64;
        out[46] = hash(&peer.0.words.w[peer.0.start..peer.0.start + PEER_WORDS - 7]);
        put_bytes(out, 47, &x.0);
        peer.0.field = Kind::Neon384;
        out[0] |= 512 * c.ecdh_prepared(w, x, k, &peer).is_ok() as u64;
    }
}

fn flipped<const L: usize>(a: [u8; L], y: &[u64], at: usize) -> [u8; L] {
    let mask: [u8; L] = bytes(y, at);
    array(|i| a[i] ^ mask[i])
}

/// One round of all calls. y holds d, k, a seed, a digest and its length, and bits to flip in the point and the
/// signature.
fn round<const L: usize>(c: &Curve<L>, w: &mut Work, y: &[u64], out: &mut [u64]) {
    let (d, k, seed) = (Secret::<L>(bytes(y, 0)), Secret::<L>(bytes(y, 9)), Secret::<32>(bytes(y, 18)));
    let all: [u8; 80] = bytes(y, 22);
    let digest = &all[..y[32] as usize];
    let mut q = or(c.public_key(w, &d), Point([[0; L]; 2]), &mut out[0], 1);
    let mut rs = or(c.sign(w, &d, &k, digest), Signature([[0; L]; 2]), &mut out[0], 2);
    put_bytes(out, 1, q.as_ref());
    put_bytes(out, 18, rs.as_ref());
    q = Point([flipped(q.0[0], y, 33), flipped(q.0[1], y, 42)]);
    rs = Signature([flipped(rs.0[0], y, 51), flipped(rs.0[1], y, 60)]);
    out[0] |= 4 * c.verify(w, &q, digest, &rs).is_ok() as u64;
    let mut shared = Secret([9; L]);
    out[0] |= 8 * c.ecdh(w, &mut shared, &k, &q, &seed).is_ok() as u64;
    put_bytes(out, 35, &shared.0);
    out[44] = hash(&w.p.m.0);
    with_key(c, w, &q, digest, &rs, out);
    with_peer(c, w, &q, &k, &seed, &mut shared, out);
    let (short, few) = (
        Peer(Comb { words: Words2 { w: [0; 9] }, start: 0, field: c.c.field.kind, method: c.c.method >> 8 }),
        Words2 { w: [0; 9] },
    );
    out[0] |= 1024 * c.ecdh_prepared(w, &mut shared, &k, &short).is_ok() as u64 + 2048 * c.prepare_key(w, few, &q).is_ok() as u64;
    out[0] |= (shared.0[0] as u64) << 12;
}

fn rounds<const L: usize>(c: &Curve<L>, w: &mut Work, x: &[u64], out: &mut [u64]) {
    if x.len() > 0 {
        round(c, w, x, out);
        rounds(c, w, &x[69..], &mut out[56..]);
    }
}

/// A comb whose doublings are written as loops.
fn loops<const L: usize>(c: &Curve<L>, w: &mut Work, last: Code) -> u64 {
    if last != NEXT {
        return 0;
    }
    let (m, mut tables) = (c.c.memory(&mut w.p), [0; PEER_WORDS]);
    m.set_slot(T0, PARAMETERS[L / 66][3]);
    m.set_slot(T1, PARAMETERS[L / 66][4]);
    m.set_slot(T3, c.c.b);
    c.step(ON_CURVE, m, &[]);
    w.p.open(Field { last, ..c.c.field }, true);
    w.p.new_comb(&c.c.shapes[SECRET], &mut tables, false);
    hash(&tables)
}

/// Rounds on one curve.
fn api<const L: usize>(x: &[u64], out: &mut [u64]) {
    let (mut words, mut w) = ([0; CURVE_WORDS], Work::new());
    out[0] = Curve::<L>::new(&mut words[1..], &mut w, Cpu(0)).is_ok() as u64;
    if let Ok(c) = Curve::<L>::new(&mut words, &mut w, Cpu(0)) {
        put(out, 1, &[hash(c.programs), hash(c.public), hash(&c.secret[..c.c.shapes[SECRET].at[17]])]);
        out[0] |= loops(&c, &mut w, x[0]) << 1;
        rounds(&c, &mut w, &x[1..], &mut out[4..]);
    }
}

/// Each operation of core that the crate uses, up to its panics.
fn library(x: &[u64], out: &mut [u64]) {
    let (a, b, c, i, j) = (x[1], x[2], x[3], x[4] as usize, x[5] as usize);
    let (wide, signed, mut nine) = ((a as u128) << 64 | c as u128, (a as i64 as i128) << 62 | c as i128, number(x, 1));
    out[0] = match x[0] {
        0 => a + b,
        1 => a - b,
        2 => a * b,
        3 => a / b ^ (a % c) << 1,
        4 => a << i,
        5 => a >> i,
        6 => ((a as i64) >> i as u32) as u64,
        7 => ((wide + b as u128 * c as u128) >> 64) as u64,
        8 => (wide.wrapping_add(wide).wrapping_sub(b as u128) >> i) as u64,
        9 => (signed.wrapping_mul(b as i64 as i128).wrapping_add(signed) >> 60) as u64,
        10 => a.wrapping_add(b).wrapping_mul(c).wrapping_sub(a).wrapping_neg(),
        11 => a as u8 as u64 + b as u32 as u64 + ((a < b) as u64) + ((a as u32 >= c as u32) as u32) as u64 + !(c as u8) as u64,
        12 => ((a as usize).div_ceil(b as usize) ^ i.saturating_sub(j) << 32) as u64,
        13 => (i.min(j) + (a as usize).min(b as usize) / 2) as u64,
        14 => (a as usize + b as usize - c as usize) as u64,
        15 => (a as usize * i) as u64 + (a as u32 / b as u32) as u64,
        16 => hash(&x[i..j]),
        17 => hash(&x[i..]) ^ hash(&x[..j]),
        18 => hash(&nine[i..j]) + nine[j],
        19 => {
            nine[i..j].fill(a);
            nine[..i][0] = b;
            nine[j..][0] = c;
            hash(&nine)
        }
        20 => {
            let (l, r) = out.split_at_mut(i);
            l.fill(1);
            r[j..].copy_from_slice(&x[..3]);
            l.len() as u64
        }
        21 => {
            let y: [u64; 3] = x[..j].try_into().unwrap();
            y[0] ^ y[2]
        }
        25 => x[..j].first_chunk::<3>().unwrap()[2] ^ element::<2>(x, i)[1],
        22 => {
            let mut y = [[a, b, c], [c, b, a]];
            y.as_flattened_mut()[i] = 7;
            y[1][j] += 1;
            hash(y.as_flattened())
        }
        23 => {
            let (p, q) = (Point([[a as u8], [b as u8]]), Signature([[b as u8], [c as u8]]));
            let same = Cpu(a as u32) == Cpu(b as u32) && Error == Error.clone();
            (p == Point(q.0)) as u64 + 2 * (q.clone() == Signature(p.clone().0)) as u64 + 4 * same as u64
        }
        24 => {
            let mut secret = Secret::<5>::zero();
            secret.0[i] = a as u8;
            crate::system::wipe(&mut secret.0[..j]);
            crate::system::prefetch(&x[..j]);
            word(&secret.0) + Work::default().once[i] + crate::other::opaque(c) / 2 + crate::other::detect() as u64
        }
        _ => {
            let mut sum = 0;
            for k in i..j {
                sum += k as u64;
            }
            for k in -3..(a % 8) as i32 - 4 {
                sum += (k + 3) as u64;
            }
            sum
        }
    }
}

pub fn case(k: u64, x: &[u64], out: &mut [u64]) {
    match k {
        0 => carries(x, out),
        1 => plain(x, out),
        2 => strings(x, out),
        3 => {
            let mut slots = [0; 40];
            modulus(x[0], &mut slots);
            put(out, 0, &slots)
        }
        4 => modular(x, out),
        5 => element_op::<p384::P384, 6>(x, out),
        6 => element_op::<p521::P521, 9>(x, out),
        7 => pairs(x, out),
        8 => digit_case(x, out),
        9 => layouts(x, out),
        10 => machine(x, out),
        11 => parameters(x, out),
        12 => choice(x, out),
        13 => programs(x, out),
        14 => api::<48>(x, out),
        15 => api::<66>(x, out),
        _ => library(x, out),
    }
}

#[cfg(test)]
#[path = "cosim.rs"]
mod cosim;
