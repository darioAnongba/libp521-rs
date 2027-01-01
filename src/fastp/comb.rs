//! Combs: how programs are written, then tables and sums from the formulas of formulas.rs. The functions here see no key
//! or nonce; points over the factor of a seed pass through write_entry.
use crate::fastp::{field::Field, machine::*, modulus::array, system::prefetch};

/// A comb holds the tables of a point P (chapter 5), and for 0 < k < n gives [2k − n]P = [2k]P. That
/// scalar is a sum of ±2^i over the places i < columns·teeth, with the bits of k + offset as signs, and of
/// 2^(columns + 1), since sums start at 2P and double it for each column. Place columns·v + j belongs to tooth v and
/// column j, and the teeth are dealt to the tables in order. A table holds column 0 for every choice of signs with its
/// top tooth positive. A kept comb has one more table, for the start. Secret combs with another join (layouts.rs) have no
/// start, and no 2^columns in their offset; with a shift, the last table has one more tooth. Public ones keep both
/// for ALONE.
#[derive(Clone, Copy)]
pub struct Shape {
    pub columns: usize,
    pub teeth: usize,
    pub count: usize,
    pub secret: bool,
    pub sides: usize, // the combs that a sum reads
    pub once: bool,
    pub offset: usize,   // the slot of (2^places − 1 − n)/2 − 2^columns
    pub at: [usize; 18], // where each table starts, in words, and where the last ends
    pub join: usize,
    pub shift: usize,
}
numbers!(usize, 0; FROM_START FROM_TOP TWO_SUMS);
// Two kept combs under public scalars; a kept comb under a secret scalar; a point seen once; one comb of PUBLIC.
numbers!(usize, 0; PUBLIC SECRET ONCE ALONE);

pub struct Parameters {
    pub field: Field,
    pub method: usize,
    pub shapes: [Shape; 4],
    pub constants: [u64; SLOT * CONSTANTS],
    pub b: [u64; 9], // four times the curve's, as ON_CURVE takes it
}

/// A program for field is being written to op. If live, it makes tables and runs on m as it is written.
pub struct Program {
    pub m: Memory,
    pub op: [u64; PIECE],
    pub field: Field,
    pub live: bool,
    pub length: usize,
    pub top: usize, // elements in use
}
pub const PIECE: usize = 512; // words of a run, and of a stored program

/// A frame hands out elements; what a function takes from its copy is free again on return.
#[derive(Clone, Copy)]
pub struct Frame(pub usize);

// The first elements are constants, then two points (X, N, F², F³) for results, the (F², F³) of a comb, and its start.
pub const FIRST: usize = 14;
pub const NONE: Run = run(0, 0);
pub const NOUGHT: Run = run(0, 1);
pub const UNITY: Run = run(1, 1);
pub const RESULT: Run = run(2, 4);
pub const SECOND: Run = run(6, 4);
pub const SCALE: Run = run(10, 2);
pub const START: Run = run(12, 2);
pub const PLANE: Run = run(16, 16); // the room of TWICE, with the state from element 4 on
pub const POINTS: usize = 16; // on a cache line, with a free element before it for join
pub const ONCE_PLACE: [usize; 6] = [2, 4, 0, 3, 5, 1]; // where once_table finds its teeth

pub const fn run(at: usize, n: usize) -> Run {
    Run { at, n }
}

impl Run {
    pub fn slice(self, from: usize, to: usize) -> Run {
        run(self.at + from, to - from)
    }
    pub fn elem(self, i: usize) -> Run {
        run(self.at + i, 1)
    }
}

impl Shape {
    /// Returns the lowest tooth of table m. That of a shift counts as the last.
    pub fn first(&self, m: usize) -> usize {
        m * (self.teeth + (self.shift > 0) as usize) / self.count
    }
    /// Says whether the comb has a start.
    fn starts(&self) -> bool {
        self.join == FROM_START || !self.secret
    }
    /// A sum has rows of points, one for each table of one comb or of two.
    pub fn rows(&self) -> usize {
        self.count * self.sides
    }
    /// Returns the digit behind the last, which names the start.
    fn last(&self) -> usize {
        self.columns * self.rows()
    }
}

/// Reads the points of a public sum, from the combs of its sides. A short loop ahead has many cache misses in flight.
pub fn pick(c: &Field, m: &mut Memory, s: &Shape, sides: (&[u64], &[u64])) {
    let (k, all, entry) = (s.columns, s.columns * s.rows(), c.entry);
    for i in 0..s.rows() {
        let (t, size) = c.row(s, sides, i);
        for j in 0..k {
            let at = entry * ((m.digit(i * k + j) >> 1) as usize & (size - 1));
            prefetch(&t[at..at + entry]);
        }
    }
    for i in 0..s.rows() {
        let (t, size) = c.row(s, sides, i);
        c.pick(
            m,
            run(POINTS + i * k, k),
            run(POINTS + all + i * k, k),
            t,
            size,
            i * k,
        );
    }
    let r = if s.sides == 2 { RESULT } else { SECOND }; // where curve.rs has these sums begin, unless at a key's start
    if s.join == FROM_START {
        c.pick(
            m,
            r.elem(0),
            r.elem(1),
            &sides.0[s.at[s.count]..],
            1,
            s.last(),
        );
    }
}

/// Counts to n from both ends in turn. Points at a random scale are written in this order, so that the loads of table do
/// not step evenly from one point to the next (chapter 13).
pub fn from_ends(k: usize, n: usize) -> usize {
    if k % 2 == 1 { n - 1 - k / 2 } else { k / 2 }
}

impl Field {
    fn entries(&self, s: &Shape, m: usize) -> usize {
        (s.at[m + 1] - s.at[m]) / self.entry
    }

    fn row<'t>(&self, s: &Shape, sides: (&'t [u64], &'t [u64]), i: usize) -> (&'t [u64], usize) {
        (
            &(if i < s.count { sides.0 } else { sides.1 })[s.at[i % s.count]..],
            self.entries(s, i % s.count),
        )
    }

    fn write_entry(
        &self,
        memory: &Memory,
        s: &Shape,
        tables: &mut [u64],
        [m, index, x, n]: [usize; 4],
    ) {
        self.table(
            memory,
            run(x, 1),
            run(n, 1),
            &mut tables[s.at[m]..],
            index,
            self.entries(s, m),
            s.secret,
        );
    }

    /// Takes the points that once_table has left at element made.
    pub fn write_once(&self, memory: &Memory, s: &Shape, tables: &mut [u64], made: usize) {
        for k in 0..32 {
            let place = from_ends(k, 32);
            let (i, j) = (place % 4, place / 4 % 4);
            let index = 8 * (3 - i) + if place < 16 { 7 - j } else { j };
            self.write_entry(
                memory,
                s,
                tables,
                [0, index, made + place, made + 32 + place],
            );
        }
    }
}

impl Program {
    pub fn open(&mut self, field: Field, live: bool) {
        (self.field, self.live, self.length, self.top) = (field, live, 0, 0);
    }

    pub fn flush(&mut self) {
        self.op[self.length] = END;
        self.field
            .run(&self.op, &mut self.m, &[], (&[], &[]), &mut []);
        self.length = 0;
    }

    pub fn emit(&mut self, code: Code, n: usize, d: usize, a: usize, b: usize) {
        // A loop has fewer than 64 instructions, and is not cut.
        if self.live && self.length >= PIECE - if code == REPEAT { 128 } else { 2 } {
            self.flush();
        }
        self.word(code | (n as u64) << 8 | (d as u64) << 16 | (a as u64) << 32 | (b as u64) << 48);
    }

    pub fn word(&mut self, x: u64) {
        self.op[self.length] = x;
        self.length += 1;
    }

    pub fn at(&self, v: Run) -> usize {
        FIELD_AT + v.at * self.field.unit
    }

    pub fn linear(&mut self, code: Code, d: Run, a: Run, b: Run) {
        let code = if code >= PLUS && code > self.field.last {
            ADD + (code > PLUS) as Code
        } else {
            code
        }; // such a field carries
        if d.n > 0 {
            self.emit(code, d.n, self.at(d), self.at(a), self.at(b));
        }
    }

    /// Sets d[i] = a[i]·b[i mod b.n], where b.n divides d.n.
    pub fn mul(&mut self, d: Run, a: Run, b: Run) {
        if b.n == 1 {
            return self.linear(MULBY, d, a, b);
        }
        for j in 0..d.n / b.n {
            let i = j * b.n;
            self.linear(MUL, d.slice(i, i + b.n), a.slice(i, i + b.n), b);
        }
    }
    pub fn sqr(&mut self, d: Run, a: Run) {
        self.linear(SQR, d, a, a)
    }
    pub fn add(&mut self, d: Run, a: Run, b: Run) {
        self.linear(ADD, d, a, b)
    }
    pub fn sub(&mut self, d: Run, a: Run, b: Run) {
        self.linear(SUB, d, a, b)
    }

    /// Sets d[i] = a[i mod a.n], where a.n divides d.n.
    pub fn mov(&mut self, d: Run, a: Run) {
        if d.n == 0 {
            return;
        }
        if a.n == 1 {
            return self.emit(FILL, d.n, self.at(d), self.at(a), 0);
        }
        for j in 0..d.n / a.n {
            self.emit(MOV, a.n, self.at(d.elem(j * a.n)), self.at(a), 0);
        }
    }

    /// Sets d = a, and in a loop to the element so many places above a as there are turns left.
    pub fn fetch(&mut self, d: Run, a: Run, turns: bool) {
        self.emit(
            FILL,
            1,
            self.at(d),
            self.at(a),
            if turns { self.field.unit } else { 0 },
        )
    }

    /// The end of chords in formulas.rs, one instruction for each run of pairs, if the machine has it.
    pub fn has_chord(&self) -> bool {
        self.field.knows(CHORDBY)
    }

    pub fn chord(&mut self, [x1, n1, x2, n2]: [Run; 4], m: Run, w: Run, c: Run) {
        let (code, n) = if w.n > 1 {
            (CHORD, w.n)
        } else {
            (CHORDBY, x1.n)
        };
        for j in 0..x1.n / n {
            let i = j * n;
            self.emit(code, n, self.at(x1.elem(i)), self.at(m.elem(i)), self.at(w));
            let low = self.at(n1.elem(i)) as u64 | (self.at(x2.elem(i)) as u64) << 16;
            self.word(low | (self.at(n2.elem(i)) as u64) << 32 | (self.at(c) as u64) << 48);
        }
    }

    pub fn set(&mut self, d: Run, slot: usize) {
        self.emit(SET, 1, self.at(d), SLOT * slot, 0)
    }
    pub fn get(&mut self, slot: usize, a: Run) {
        self.emit(GET, 1, SLOT * slot, self.at(a), 0)
    }

    pub fn invert(&mut self, d: usize, a: usize, m: usize, public: bool) {
        self.emit(
            INVERT,
            self.field.limbs | (public as usize) << 4,
            (SLOT * d) | (self.field.passes << 11),
            SLOT * a,
            SLOT * m,
        )
    }

    pub fn take(&mut self, f: &mut Frame, n: usize) -> Run {
        if n >= 8 {
            f.0 = (f.0 + 7) & !7; // long runs start on a cache line of a field with lanes
        }
        f.0 += n;
        if f.0 > self.top {
            self.top = f.0;
        }
        run(f.0 - n, n)
    }

    pub fn takes<const K: usize>(&mut self, f: &mut Frame, n: [usize; K]) -> [Run; K] {
        let mut v = [run(0, 0); K];
        for i in 0..K {
            v[i] = self.take(f, n[i]);
        }
        v
    }

    /// Brings the points (x[i], n[i]) over F, with z = (F², F³), over 1.
    pub fn affine(&mut self, x: Run, n: Run, z: Run, public: bool) {
        self.get(T3, z.elem(1));
        if !public {
            self.emit(CHECK, 0, 0, SLOT * T3, SLOT * P);
        }
        self.invert(T3, T3, P, public);
        self.set(z.elem(1), T3); // 1/F³
        if n.at + n.n == z.at {
            // neighbours take one call
            self.mul(run(n.at, n.n + 1), run(n.at, n.n + 1), z.elem(1));
        } else {
            self.mul(n, n, z.elem(1));
            self.mul(z.elem(0), z.elem(0), z.elem(1)); // 1/F
        }
        self.sqr(z.elem(0), z.elem(0));
        self.mul(x, x, z.elem(0));
    }

    /// Sets SCALE = (F², F³) for the F in the slot T2.
    pub fn factor(&mut self) {
        self.set(SCALE.elem(1), T2);
        self.sqr(SCALE.elem(0), SCALE.elem(1));
        self.mul(SCALE.elem(1), SCALE.elem(1), SCALE.elem(0));
    }

    /// Brings affine points over the F of SCALE = (F², F³).
    fn over_scale(&mut self, x: Run, n: Run) {
        self.mul(x, x, SCALE.elem(0));
        self.mul(n, n, SCALE.elem(1));
    }

    /// Writes table m, the points T[top] ± … ± T[0] for teeth T over z, up to 32 at a time. Bit v of an index is set if
    /// T[v] is added. The points are affine, or over the F of SCALE if blind.
    pub fn kept_table(
        &mut self,
        mut f: Frame,
        s: &Shape,
        tables: &mut [u64],
        m: usize,
        t: [Run; 2],
        z: Run,
        blind: bool,
    ) {
        let top = t[0].n - 1;
        let low = top.min(5);
        let high = top - low;
        let (mut rows, mut heads, mut points, mut copies) =
            ([NONE; 2], [NONE; 2], [NONE; 2], [NONE; 2]);
        for i in 0..2 {
            // x, then n: the high teeth go first, and take along the low ones and z
            [rows[i], heads[i], points[i], copies[i]] =
                self.takes(&mut f, [top + 1, 1 << high, 1 << low, low + 1]);
            self.mov(rows[i].slice(0, high), t[i].slice(low, top));
            self.mov(rows[i].slice(high, top), t[i].slice(0, low));
            self.mov(rows[i].elem(top), z.elem(i));
            self.mov(heads[i].elem(0), t[i].elem(top));
        }
        let over = self.take(&mut f, 2);
        self.grow(f, [heads[0], heads[1], rows[0], rows[1]], 1, high);
        for j in 0..1 << high {
            for i in 0..2 {
                self.mov(points[i].elem(0), heads[i].elem(j));
                self.mov(copies[i], rows[i].slice(high, top + 1));
            }
            self.grow(f, [points[0], points[1], copies[0], copies[1]], 1, low);
            for i in 0..2 {
                self.mov(over.elem(i), copies[i].elem(low));
            }
            self.affine(points[0], points[1], over, true);
            if blind {
                self.over_scale(points[0], points[1]);
            }
            self.flush();
            for k in 0..1 << low {
                let i = from_ends(k, 1 << low);
                let index = (1 << top) - 1 - (j << low | i); // grow sets the bits of the teeth that it takes off
                self.field.write_entry(
                    &self.m,
                    s,
                    tables,
                    [m, index, points[0].at + i, points[1].at + i],
                );
            }
        }
    }

    /// Fills the last table with the point (x, n) over z, since SCAN reads all of a table. It uses up z.
    fn kept_start(&mut self, s: &Shape, tables: &mut [u64], x: Run, n: Run, z: Run, blind: bool) {
        self.affine(x, n, z, true);
        if blind {
            self.over_scale(x, n);
        }
        self.flush();
        for i in 0..self.field.entries(s, s.count) {
            self.field
                .write_entry(&self.m, s, tables, [s.count, i, x.at, n.at]);
        }
    }

    /// Makes the table of a point seen once as U ± V, for the four points U = T5 ± T4 ± T3 and V = T2 ± T1 ± T0, in three
    /// levels where grow takes five. t holds x and n of T2, T5, T0, T3, T1, T4, the start, and the (F², F³) of all. The
    /// points keep their F, which goes to SCALE, and wait for write_once at the element returned: U[i] + V[j] at 4j + i,
    /// then the differences, then the n of all.
    fn once_table(&mut self, mut f: Frame, t: [Run; 2]) -> usize {
        let points = self.take(&mut f, 64);
        let (u, mut v, mut halves) = (
            [points.slice(0, 32), points.slice(32, 64)],
            [NONE; 2],
            [NONE; 2],
        );
        for i in 0..2 {
            [halves[i], v[i]] = self.takes(&mut f, [8, 16]);
            self.mov(halves[i].slice(0, 2), t[i].slice(0, 2));
        }
        self.grow(
            f,
            [halves[0], halves[1], t[0].slice(2, 8), t[1].slice(2, 8)],
            2,
            2,
        );
        for i in 0..2 {
            for j in 0..4 {
                self.mov(v[i].slice(4 * j, 4 * j + 4), halves[i].elem(2 * j));
                self.mov(u[i].elem(j), halves[i].elem(2 * j + 1));
            }
            self.mov(u[i].slice(4, 8), u[i].slice(0, 4));
            self.mov(u[i].slice(8, 16), u[i].slice(0, 8));
        }
        self.level(
            f,
            [u[0], u[1], v[0], v[1]],
            [t[0].slice(6, 8), t[1].slice(6, 8)],
            1,
        );
        for i in 0..2 {
            self.mov(START.elem(i), t[i].elem(6));
            self.mov(SCALE.elem(i), t[i].elem(7));
        }
        points.at
    }

    /// Doubles the state in PLANE n times.
    pub fn twice(&mut self, n: usize) {
        if self.field.last >= TWICE {
            return self.emit(TWICE, n, self.at(PLANE), 0, 0);
        }
        self.emit(REPEAT, n, 0, 0, 0);
        self.plane_double(PLANE.slice(4, 12));
        self.emit(NEXT, 0, 0, 0, 0);
    }

    /// Copies the state in PLANE to place i of the runs that plane_leave takes.
    pub fn keep(&mut self, [x, n, z, h]: [Run; 4], i: usize) {
        self.mov(n.elem(i), PLANE.elem(4));
        self.mov(z.elem(i), PLANE.elem(5));
        self.mov(x.elem(i), PLANE.elem(6));
        self.mov(h.elem(i), PLANE.elem(7));
    }

    /// Makes the table of ONCE from the states of its six teeth and the start, as keep has left them. The factor in T2
    /// enters as the Z of one more point. It returns what once_table returns.
    pub fn once_from(&mut self, f: Frame, [x, n, z, h]: [Run; 4], over: Run) -> usize {
        self.plane_leave(
            f,
            [x.slice(0, 7), n.slice(0, 7), z.slice(0, 7), h.slice(0, 7)],
        );
        self.mov(x.elem(7), NOUGHT);
        self.mov(n.elem(7), NOUGHT);
        self.set(z.elem(7), T2);
        self.common(f, x, n, z, over);
        self.mov(x.elem(7), over.elem(0));
        self.mov(n.elem(7), over.elem(1));
        self.once_table(f, [x, n])
    }

    /// Makes the tables of the public point P whose state ON_CURVE has left in PLANE. If blind (always, for a point seen
    /// once) they lie over the factor in T2, which is not zero. It returns what once_table returns.
    pub fn new_comb(&mut self, s: &Shape, tables: &mut [u64], blind: bool) -> usize {
        let mut f = Frame(PLANE.at + PLANE.n);
        let [over, shifted] = self.takes(&mut f, [2, if s.shift > 0 { 4 } else { 0 }]);
        if blind && !s.once {
            self.factor();
        }
        for m in 0..s.count {
            // The teeth [2^(columns·v)]P, and behind those of the first table the start 2P, if any, each over its own Z.
            let (mut g, teeth) = (f, s.first(m + 1) - s.first(m));
            let started = m == 0 && s.starts();
            let (all, more) = (teeth + started as usize, s.shift > 0 && m == s.count - 1);
            let [x, n, z, h] = self.takes(&mut g, [all + 1; 4]);
            for v in 0..teeth - more as usize {
                if started && v == 1 {
                    self.twice(1);
                    self.keep([x, n, z, h], teeth);
                    if s.columns > 1 {
                        self.twice(s.columns - 1);
                    }
                } else if s.shift > 0 && m == 0 && v == 1 {
                    self.twice(s.shift);
                    self.mov(shifted, PLANE.slice(4, 8));
                    self.twice(s.columns - s.shift);
                } else if m > 0 || v > 0 {
                    self.twice(s.columns);
                }
                self.keep([x, n, z, h], if s.once { ONCE_PLACE[v] } else { v });
            }
            if more {
                // the last table has [2^shift]P as its top tooth
                self.mov(PLANE.slice(4, 8), shifted);
                self.keep([x, n, z, h], teeth - 1);
            }
            if s.once {
                return self.once_from(g, [x, n, z, h], over);
            }
            self.plane_leave(
                g,
                [
                    x.slice(0, all),
                    n.slice(0, all),
                    z.slice(0, all),
                    h.slice(0, all),
                ],
            );
            self.common(g, x.slice(0, all), n.slice(0, all), z.slice(0, all), over);
            self.kept_table(
                g,
                s,
                tables,
                m,
                [x.slice(0, teeth), n.slice(0, teeth)],
                over,
                blind,
            );
            if started {
                self.kept_start(s, tables, x.elem(teeth), n.elem(teeth), over, blind);
            }
        }
        0
    }

    /// Sets R ← 2R + T for the columns T = (xs[j], ns[j]) over 1, from the last down. R = (X, N, F², F³), with F = 1
    /// unless begun. N is left out unless both. It overwrites xs[−1] and ns[c], which sum has free or is done with.
    pub fn join(&mut self, mut f: Frame, r: Run, xs: Run, ns: Run, begun: bool, both: bool) {
        let (c, before, d) = (xs.n, run(xs.at - 1, 1), self.take(&mut f, 28));
        let s = d.slice(15, 20);
        let [_, e, x, w, b] = array(|i| s.elem(i));
        self.mov(before, NOUGHT); // no column follows the last,
        self.mov(ns.elem(c), NOUGHT); // and none goes before the first
        self.mov(s.slice(0, 2), r.slice(2, 4));
        self.add(x, r.elem(0), NOUGHT); // STEP takes limbs as a sum leaves them
        self.add(w, r.elem(1), NOUGHT);
        if begun {
            self.mul(b, xs.elem(c - 1), r.elem(2));
        } else {
            self.mov(b, xs.elem(c - 1));
        }
        if self.field.last >= STEP {
            self.emit(STEP, c, self.at(d), self.at(xs), self.at(ns));
        } else {
            self.emit(REPEAT, c, 0, 0, 0);
            for i in 0..4 {
                self.fetch(
                    d.elem(i),
                    [xs.elem(0), ns.elem(0), ns.elem(1), before][i],
                    true,
                );
            }
            self.step(f, s, d.slice(0, 4));
            self.emit(NEXT, 0, 0, 0, 0);
        }
        self.mov(r.elem(0), x);
        if both {
            self.mul(r.elem(1), ns.elem(0), e);
            self.sub(r.elem(1), w, r.elem(1));
        }
        self.mov(r.slice(2, 4), s.slice(0, 2));
    }

    /// Makes the digits of the numbers in the slots u, and reads the points, and a kept start into r, unless they are
    /// left to pick. The digits for u[0] allow for the start if started.
    fn look_up(&mut self, s: &Shape, u: [usize; 2], started: bool, xs: Run, ns: Run, r: Run) {
        let c = s.columns;
        self.emit(
            WADD,
            0,
            SLOT * WORK,
            SLOT * u[0],
            SLOT * if started { s.offset } else { BARE },
        );
        if s.sides == 2 {
            self.emit(WADD, 0, SLOT * (WORK + 1), SLOT * u[1], SLOT * BARE);
        }
        for i in 0..s.rows() {
            let m = i % s.count;
            self.emit(
                DIGITS,
                c,
                i * c,
                SLOT * (WORK + i / s.count),
                s.first(m) | (s.first(m + 1) - 1) << 8,
            );
            if s.secret {
                self.scan(
                    s,
                    m,
                    xs.slice(i * c, i * c + c),
                    ns.slice(i * c, i * c + c),
                    i * c,
                );
            }
        }
        if s.once || s.join != FROM_START {
            return;
        }
        self.emit(DIGITS, 1, s.last(), SLOT * ONE, 0); // entry 0, not negated
        if s.secret {
            self.scan(s, s.count, r.elem(0), r.elem(1), s.last());
        }
    }

    fn scan(&mut self, s: &Shape, m: usize, x: Run, n: Run, digit: usize) {
        self.emit(SCAN, x.n, self.at(x), self.at(n), digit);
        self.word(s.at[m] as u64 | (self.field.entries(s, m) as u64) << 32);
    }

    /// Adds rows of c points, column by column, on one denominator a column and level, until no more than left are left.
    /// The sums take the place of the first rows, and over gets the F of each column.
    fn levels(
        &mut self,
        f: Frame,
        xs: Run,
        ns: Run,
        c: usize,
        rows: usize,
        left: usize,
        over: Run,
    ) {
        let mut n = rows;
        while n > left {
            // Of an odd number, the row in the middle waits.
            let k = n / 2 * c;
            let o = n * c - k;
            let pairs = [
                xs.slice(0, k),
                ns.slice(0, k),
                xs.slice(o, o + k),
                ns.slice(o, o + k),
            ];
            let by = self.level(f, pairs, [xs.slice(k, o), ns.slice(k, o)], c);
            if n == rows {
                self.mov(over, by);
            } else {
                self.mul(over, over, by);
            }
            n -= n / 2;
        }
    }

    /// Adds the rows ≥ 3 up. The sums take the place of the first row, over one F, and z = (F², F³).
    pub fn tree(&mut self, f: Frame, xs: Run, ns: Run, c: usize, rows: usize, over: Run, z: Run) {
        self.levels(f, xs, ns, c, rows, 2, over);
        self.last_level(
            f,
            [
                xs.slice(0, c),
                ns.slice(0, c),
                xs.slice(c, 2 * c),
                ns.slice(c, 2 * c),
            ],
            over,
            z,
        );
    }

    /// Sets r = (X, N, F², F³) to [2a]A + [2b]B for the numbers a and b in the slots u, and A of shape s. One side has
    /// no B, unless keyed: then B is a point seen once, of the shape key, and the columns of A join its lowest. N is
    /// left out unless both. F is zero if a level or a step failed, which for one point alone takes a = 0
    /// (c/curve.c, shapes). For a public shape the program stops for pick, and goes on at the instruction returned.
    pub fn sum(
        &mut self,
        s: &Shape,
        u: [usize; 2],
        r: Run,
        both: bool,
        key: &Shape,
        keyed: bool,
    ) -> usize {
        let (c, all, mut resume) = (s.columns, s.columns * s.rows(), 0);
        let (mut f, xs, ns, z) = (
            Frame(POINTS),
            run(POINTS, all),
            run(POINTS + all, all),
            r.slice(2, 4),
        );
        self.take(&mut f, 2 * all + s.once as usize); // join writes behind the first row
        let [over, t] = self.takes(&mut f, [if s.once { 0 } else { c }, 4]);
        self.look_up(
            s,
            u,
            !keyed && (s.secret || s.join == FROM_START),
            xs,
            ns,
            r,
        );
        if !s.secret {
            self.emit(END, 0, 0, 0, 0);
            resume = self.length;
        }
        if s.join == TWO_SUMS {
            self.levels(f, xs, ns, c, s.rows(), 4, over);
            self.two_sums(
                f,
                [xs, ns],
                c,
                if s.rows() > 4 { over } else { NONE },
                r,
                both,
            );
            return resume;
        }
        if s.join == FROM_TOP {
            self.tree(f, xs, ns, c, s.rows(), over, z);
            self.mov(t.elem(0), xs.elem(c - 1));
            self.mov(t.elem(1), ns.elem(c - 1));
            self.mov(t.slice(2, 4), UNITY);
            self.join(f, t, xs.slice(0, c - 1), ns.slice(0, c - 1), false, both);
            self.mul(z, z, t.slice(2, 4));
            self.mov(r.slice(0, 2), t.slice(0, 2));
            return resume;
        }
        self.mov(
            t.slice(0, 2),
            if s.once || keyed {
                START
            } else {
                r.slice(0, 2)
            },
        );
        self.mov(t.slice(2, 4), UNITY);
        if !s.once {
            self.tree(f, xs, ns, c, s.rows(), over, z);
        }
        let (xs, ns) = (xs.slice(0, c), ns.slice(0, c));
        if keyed {
            let [kx, kn] = self.takes(&mut f, [key.columns, key.columns + 1]);
            self.look_up(key, [u[1]; 2], true, kx, kn, NONE);
            // The key's columns are over the F of SCALE, those of A over that of z. The lowest of both are brought over
            // the product and added, which changes z. R begins over the F of SCALE alone.
            self.over_scale(xs, ns);
            self.mul(kx.slice(0, c), kx.slice(0, c), z.elem(0));
            self.mul(kn.slice(0, c), kn.slice(0, c), z.elem(1));
            self.level(
                f,
                [xs, ns, kx.slice(0, c), kn.slice(0, c)],
                [z.elem(0), z.elem(1)],
                1,
            );
            self.join(f, t, kx.slice(c, kx.n), kn.slice(c, kx.n), false, true);
        }
        if !s.once {
            self.mul(t.slice(0, 2), t.slice(0, 2), z); // on the curve where the columns are affine
        }
        self.join(f, t, xs, ns, keyed, both);
        if keyed {
            self.mul(z, z, SCALE);
        }
        self.mul(z, if s.once { SCALE } else { z }, t.slice(2, 4));
        self.mov(r.slice(0, 2), t.slice(0, 2));
        resume
    }
}
