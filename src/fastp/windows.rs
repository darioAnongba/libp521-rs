//! Other ways to multiply a point seen once, for Curve::with: tables of odd multiples, and a chain of doublings in which the
//! tangent is a coordinate. c/windows.c has the layouts and says why no addition fails; the formulas are in gen/chains.
use crate::fastp::{chains::*, comb::*, field::Field, machine::*, modulus::*};

// The numbers of a chain, the parts of one, and places in its room, as in c/windows.c and gen/chains.go.
numbers!(usize, 0; TABLES TEETH FACTOR_X FACTOR_N TURNS LAST_TURNS PARTS SELECTED ROOM AT);
numbers!(usize, 0; ENTER DOUBLE SEAM LEAVE);
const GIVEN: usize = 6;
const RESULTS: usize = 12;
const ZERO_AT: usize = 254;
const SPARE: usize = 136; // behind the digits of the scalar
// ECDH finds the constants of its method in T1, SQUARE and ONES.
pub const SQUARE: usize = WORK + 2;
pub const ONES: usize = WORK + 3;

/// The methods of [crate::fastp::Curve::with]: the tables, and the doubling and addition.
pub mod method {
    /// One table; seven products, second form.
    pub const SEVEN: usize = 1;
    /// One table; seven products, first form.
    pub const SEVEN_FIRST: usize = 2;
    /// One table; eight products.
    pub const EIGHT: usize = 3;
    /// One table; two doublings in five products and nine squares.
    pub const SLOPE: usize = 4;
    /// One table; two products and six squares.
    pub const SIX: usize = 5;
    /// Paired windows; as SEVEN.
    pub const PAIRED: usize = 6;
    /// Paired windows; the last line is kept, and 3X.
    pub const TRIPLED: usize = 7;
    /// Paired windows; the addition in nine pairs of products.
    pub const NINE: usize = 8;
    /// Four parts; the last line is kept, and the result selected.
    pub const SPLIT: usize = 9;
    /// Four parts; a window in thirteen rounds of four products.
    pub const ROUNDS: usize = 10;
}

#[derive(Clone, Copy)]
pub struct Windows {
    chain: [i32; 14],
    tables: usize,
    teeth: usize,
    columns: usize,
    width: usize,
    gap: usize,
}

impl Windows {
    pub fn new(method: usize, bits: usize) -> Windows {
        let chain = CHAINS[method - 1];
        let (tables, teeth) = (chain[TABLES] as usize, chain[TEETH] as usize);
        let columns = bits.div_ceil(tables * teeth);
        let width = if tables == 2 { 2 * teeth } else { teeth };
        Windows {
            chain,
            tables,
            teeth,
            columns,
            width,
            gap: if tables == 4 { teeth * columns } else { teeth },
        }
    }

    fn number(&self, i: usize) -> usize {
        self.chain[i] as usize
    }

    /// Returns offset; for the selection, minus the square of the k at which the last addition fails, as WMUL squares, and
    /// 2^540 − 1. n is the modulus with its constants.
    pub fn constants(&self, n: &[u64], words: usize) -> [Words; 3] {
        let (places, order) = (self.tables * self.teeth * self.columns, array(|i| n[i]));
        let mut all = [0; 9];
        all[places / 64] = 1 << (places % 64);
        all = sub(&all, &order).0;
        let mut offset = array(|i| all[i] >> 1);
        for i in 0..8 {
            offset[i] |= all[i + 1] << 63;
        }
        let mut bad = add(&offset, &order); // the signs of S = n, which change at the places of the last column
        for i in 0..self.tables * self.teeth {
            let place = self.gap * (i / self.teeth) + i % self.teeth;
            bad[place / 64] ^= 1 << (place % 64);
        }
        bad = reduce(&sub(&bad, &offset).0, &order);
        bad = mul(&bad, &bad, n, words);
        [
            offset,
            sub(&order, &bad).0,
            sub(
                &[0, 0, 0, 0, 0, 0, 0, 0, 1 << 28],
                &[1, 0, 0, 0, 0, 0, 0, 0, 0],
            )
            .0,
        ]
    }

    fn rows(&self) -> usize {
        self.tables.min(2)
    }
}

impl Field {
    pub fn write_windows(
        &self,
        memory: &Memory,
        w: &Windows,
        once: &Shape,
        tables: &mut [u64],
        made: usize,
    ) {
        if w.tables == 1 {
            return self.write_once(memory, once, tables, made);
        }
        let size = 32 / w.tables;
        for k in 0..32 {
            let place = from_ends(k, 32); // grow sets the bits of the teeth that it takes off
            let table = &mut tables[place % w.tables * size * self.entry..];
            self.table(
                memory,
                run(made + place, 1),
                run(made + 32 + place, 1),
                table,
                size - 1 - place / w.tables,
                size,
                true,
            );
        }
    }
}

impl Program {
    /// Makes the entries from the state that ON_CURVE has left, over the factor in T2. They keep their F, which goes to
    /// SCALE, and wait for write_windows at the element returned: 32 x, then 32 n.
    pub fn window_tables(&mut self, w: &Windows, once: &Shape) -> usize {
        if w.tables == 1 {
            // a comb whose teeth are neighbours
            return self.new_comb(
                &Shape {
                    columns: 1,
                    ..*once
                },
                &mut [],
                true,
            );
        }
        let (mut f, all) = (Frame(PLANE.at + PLANE.n), w.tables * w.teeth);
        let low = all - w.tables;
        let [over, x, n, z, h] = self.takes(&mut f, [2, all + 1, all + 1, all + 1, all + 1]);
        for i in 0..all {
            // tooth v of table m goes to row v
            if i > 0 {
                self.twice(if i % w.teeth > 0 {
                    1
                } else {
                    w.gap - w.teeth + 1
                });
            }
            self.keep([x, n, z, h], i % w.teeth * w.tables + i / w.teeth);
        }
        self.plane_leave(
            f,
            [
                x.slice(0, all),
                n.slice(0, all),
                z.slice(0, all),
                h.slice(0, all),
            ],
        );
        self.mov(x.elem(all), NOUGHT); // the factor enters as the Z of one more point
        self.mov(n.elem(all), NOUGHT);
        self.set(z.elem(all), T2);
        self.common(f, x, n, z, over);
        let (points, t) = (self.take(&mut f, 64), [x, n]);
        for i in 0..2 {
            self.mov(
                points.slice(32 * i, 32 * i + w.tables),
                t[i].slice(low, all),
            );
            self.mov(t[i].elem(low), over.elem(i));
        }
        let rows = [
            points.slice(0, 32),
            points.slice(32, 64),
            x.slice(0, low + 1),
            n.slice(0, low + 1),
        ];
        self.grow(f, rows, w.tables, w.teeth - 1);
        for i in 0..2 {
            self.mov(SCALE.elem(i), t[i].elem(low));
        }
        points.at
    }

    fn play(&mut self, room: Run, w: &Windows, part: usize, times: usize) {
        let (from, length) = (
            w.number(AT + part),
            w.number(AT + part + 1) - w.number(AT + part),
        );
        for i in 0..times * length {
            let (code, s) = STEPS[from + i % length];
            let [n, d, a, b] = array(|k| s[k] as usize);
            let a = if a >= ZERO_AT {
                run(a - ZERO_AT, 1)
            } else {
                room.elem(a)
            };
            let b = if b >= ZERO_AT {
                run(b - ZERO_AT, 1)
            } else {
                room.elem(b)
            };
            if code == FILL {
                self.mov(room.elem(d), a);
            } else {
                self.linear(code, room.slice(d, d + n), a, b);
            }
        }
    }

    /// Multiplies v by k, which is not zero.
    fn times(&mut self, mut f: Frame, v: Run, k: i32) {
        let ([was, zeros], size) = (self.takes(&mut f, [v.n; 2]), k.unsigned_abs());
        if k == 1 {
            return;
        }
        let top = size.ilog2();
        self.mov(was, v);
        self.mov(zeros, NOUGHT);
        for i in 0..top {
            self.add(v, v, v);
            if size >> (top - 1 - i) & 1 == 1 {
                self.add(v, v, was);
            }
            self.sub(v, v, zeros);
        }
        if k < 0 {
            self.sub(v, zeros, v);
        }
    }

    /// Sets (X, F²) in RESULT to the pair at RESULTS, or to the one behind it if the k in T0 is one of the two at which the
    /// last addition fails. A digit has the sign of that test, and SCAN gives it to the n of an entry. Both numbers come
    /// out times twice that n, which is not zero.
    fn choose(&mut self, mut f: Frame, room: Run) {
        let ([sum, gap, x, n], pair) =
            (self.takes(&mut f, [2; 4]), room.slice(RESULTS, RESULTS + 2));
        self.emit(WADD, 0, SLOT * T3, SLOT * T0, SLOT * ZERO);
        self.emit(
            WMUL,
            self.field.bits.div_ceil(64),
            SLOT * T3,
            SLOT * T0,
            SLOT * N,
        );
        self.emit(WADD, 0, SLOT * T3, SLOT * T3, SLOT * SQUARE);
        self.emit(REDUCE, 0, SLOT * T3, SLOT * T3, SLOT * N);
        self.emit(WADD, 0, SLOT * T3, SLOT * T3, SLOT * ONES); // bit 540 is clear for 0 alone
        self.emit(DIGITS, 1, SPARE, SLOT * T3 + 8, 28 | 28 << 8);
        self.emit(DIGITS, 3, SPARE + 1, SLOT * ONE, 0); // the first names entry 0, not negated
        self.emit(SCAN, 2, self.at(x), self.at(n), SPARE);
        self.word(8 << 32); // the first of four tables
        self.add(sum, pair, room.slice(RESULTS + 2, RESULTS + 4));
        self.sub(gap, pair, room.slice(RESULTS + 2, RESULTS + 4));
        self.mul(sum, sum, n.elem(1));
        self.mul(gap, gap, n.elem(0));
        self.add(RESULT.elem(0), sum.elem(0), gap.elem(0));
        self.add(RESULT.elem(2), sum.elem(1), gap.elem(1));
    }

    /// Reads the entries of all tables for the columns from j to j + k. Each digit has a place of its own.
    fn entries(&mut self, w: &Windows, xs: Run, ns: Run, j: usize, k: usize) {
        let size = 32 / w.tables;
        for i in 0..xs.n {
            let place = w.gap * (i / k) + w.width * (j + i % k);
            self.emit(
                DIGITS,
                1,
                4 * j + i,
                SLOT * WORK + place / 64,
                (place % 64) | (place % 64 + w.teeth - 1) << 8,
            );
        }
        if xs.n % 4 > 0 {
            // digits of no use to the end of their word, which then has the top bit of all digits
            self.emit(DIGITS, 4 - xs.n % 4, xs.n, SLOT * ONE, 0);
        }
        for m in 0..w.tables {
            self.emit(
                SCAN,
                k,
                self.at(xs.elem(m * k)),
                self.at(ns.elem(m * k)),
                4 * j + m * k,
            );
            self.word((m * size * self.field.entry) as u64 | (size as u64) << 32);
        }
    }

    /// Leaves one or two rows of points for the k in T0. Four rows are added in pairs, on one denominator a column, which
    /// stands behind the points; there is room for half of the columns at a time.
    pub fn window_points(&mut self, w: &Windows) {
        let (mut f, c) = (Frame(POINTS), w.columns);
        let [xs, ns, over] = self.takes(
            &mut f,
            [
                w.rows() * c,
                w.rows() * c,
                if w.tables == 4 { c } else { 0 },
            ],
        );
        self.emit(WADD, 0, SLOT * WORK, SLOT * T0, SLOT * T1);
        if w.tables < 4 {
            return self.entries(w, xs, ns, 0, c);
        }
        for half in 0..2 {
            let (mut g, j, k) = (f, half * (c / 2), if half == 0 { c / 2 } else { c - c / 2 });
            let [x, n] = self.takes(&mut g, [4 * k; 2]);
            self.entries(w, x, n, j, k);
            let pairs = [
                x.slice(0, 2 * k),
                n.slice(0, 2 * k),
                x.slice(2 * k, 4 * k),
                n.slice(2 * k, 4 * k),
            ];
            let by = self.level(g, pairs, [NONE; 2], k);
            self.mov(over.slice(j, j + k), by);
            for i in 0..2 {
                self.mov(
                    xs.slice(i * c + j, i * c + j + k),
                    x.slice(i * k, i * k + k),
                );
                self.mov(
                    ns.slice(i * c + j, i * c + j + k),
                    n.slice(i * k, i * k + k),
                );
            }
        }
    }

    /// Then sets X and F² in RESULT to those of [2k]P.
    pub fn window_sum(&mut self, w: &Windows) {
        let (mut f, c, parts, z) = (
            Frame(POINTS),
            w.columns,
            w.number(PARTS),
            RESULT.slice(2, 4),
        );
        let (all, top) = (w.rows() * c, c - 1);
        let [xs, ns, over, x, n] =
            self.takes(&mut f, [all, all, if w.tables == 4 { c } else { 0 }, 3, 3]);
        if w.tables == 2 {
            // The level takes along F², F³ and what it does not add: the parts of the top column.
            let k = c - parts;
            for i in 0..2 * parts {
                self.mov(x.elem(i), xs.elem(top + i * c));
                self.mov(n.elem(i), ns.elem(top + i * c));
            }
            self.mov(x.elem(2), SCALE.elem(0));
            self.mov(n.elem(2), SCALE.elem(1));
            let pairs = [
                xs.slice(0, k),
                ns.slice(0, k),
                xs.slice(c, c + k),
                ns.slice(c, c + k),
            ];
            self.level(
                f,
                pairs,
                [x.slice(2 - 2 * parts, 3), n.slice(2 - 2 * parts, 3)],
                1,
            );
            if parts > 0 {
                self.mov(xs.elem(top), x.elem(0));
                self.mov(ns.elem(top), n.elem(0));
            }
            self.mov(SCALE.elem(0), x.elem(2));
        }
        if w.tables == 4 {
            self.last_level(
                f,
                [
                    xs.slice(0, c),
                    ns.slice(0, c),
                    xs.slice(c, all),
                    ns.slice(c, all),
                ],
                over,
                z,
            );
            self.mul(SCALE.elem(0), SCALE.elem(0), z.elem(0));
        }
        self.times(f, xs.slice(1, c), w.chain[FACTOR_X]);
        self.times(f, ns.slice(1, c), w.chain[FACTOR_N]);
        let room = self.take(&mut f, w.number(ROOM));
        let given = room.slice(GIVEN, GIVEN + 5);
        self.mov(given.elem(0), xs.elem(top));
        self.mov(given.elem(1), ns.elem(top));
        if parts > 0 {
            self.mov(given.elem(2), x.elem(1));
            self.mov(given.elem(3), n.elem(1));
        }
        self.mov(given.elem(4), SCALE.elem(0));
        self.play(room, w, ENTER, 1);
        self.emit(REPEAT, c - 2, 0, 0, 0);
        self.play(room, w, DOUBLE, w.number(TURNS));
        self.emit(
            FILL,
            1,
            self.at(given.elem(0)),
            self.at(xs.elem(1)),
            self.field.unit,
        );
        self.emit(
            FILL,
            1,
            self.at(given.elem(1)),
            self.at(ns.elem(1)),
            self.field.unit,
        );
        self.play(room, w, SEAM, 1);
        self.emit(NEXT, 0, 0, 0, 0);
    }

    /// The last window.
    pub fn window_end(&mut self, w: &Windows) {
        let (mut f, c) = (Frame(POINTS), w.columns);
        let [xs, ns, _, _, _, room] = self.takes(
            &mut f,
            [
                w.rows() * c,
                w.rows() * c,
                if w.tables == 4 { c } else { 0 },
                3,
                3,
                w.number(ROOM),
            ],
        );
        self.play(room, w, DOUBLE, w.number(LAST_TURNS));
        self.mov(room.elem(GIVEN), xs.elem(0));
        self.mov(room.elem(GIVEN + 1), ns.elem(0));
        self.play(room, w, LEAVE, 1);
        if w.number(SELECTED) > 0 {
            self.choose(f, room);
        } else {
            let r = room.slice(RESULTS, RESULTS + 4);
            self.join(f, r, xs.elem(0), ns.elem(0), true, false);
            self.mov(RESULT.elem(0), r.elem(0));
            self.mov(RESULT.elem(2), r.elem(2));
        }
        self.mul(RESULT.elem(2), RESULT.elem(2), SCALE.elem(0));
    }
}
