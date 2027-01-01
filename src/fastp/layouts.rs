//! The layouts of combs that are kept and read under secrets, and the joining of columns by two sums (chapters 5, 6).
use crate::fastp::{comb::*, field::Field, machine::*};

/// Columns, tables, join and shift, by field for method 0 and by curve for the others. c/layouts.c says why the additions
/// cannot fail for them.
#[rustfmt::skip]
const BEST: [[usize; 4]; 15] = [
    [4, 16, TWO_SUMS, 0], [6, 15, TWO_SUMS, 0], // portable: P-384, P-521
    [4, 14, FROM_TOP, 3], [8, 10, FROM_TOP, 0], // mulx
    [8, 8, FROM_TOP, 7],  [8, 10, FROM_TOP, 0], // avx2
    [8, 8, FROM_TOP, 7],  [8, 11, FROM_TOP, 0], // ifma
    [4, 16, FROM_TOP, 3], [10, 8, FROM_TOP, 0], // neon
    [4, 16, FROM_TOP, 3], [10, 8, FROM_TOP, 0], // sve
    [4, 14, FROM_TOP, 3],                       // words
    [8, 8, FROM_TOP, 7],  [8, 11, FROM_TOP, 0], // ifma128
];
const OTHERS: [[[usize; 4]; 2]; 4] = [
    [[8, 8, FROM_TOP, 7], [8, 11, FROM_TOP, 0]], // COMB_EIGHT
    [[4, 16, FROM_TOP, 3], [10, 8, FROM_TOP, 0]], // COMB_TOP
    [[4, 16, TWO_SUMS, 0], [6, 15, TWO_SUMS, 0]], // COMB_SUMS
    [[14, 4, TWO_SUMS, 0], [19, 4, TWO_SUMS, 0]], // COMB_FOURS
];

/// Returns nothing for COMB_START.
pub fn layout(field: &Field, method: usize) -> Option<[usize; 4]> {
    match method >> 8 {
        0 => Some(BEST[field.kind as usize]),
        1 => None,
        comb => Some(OTHERS[comb - 2][field.bits / 521]),
    }
}

#[allow(non_snake_case)]
impl Program {
    /// Ends k chords between points over F, as chords in formulas.rs does: slope has the k products m·l and s the sums of
    /// the x, each with one more element behind, in which s has Q. The sums (x, n) are over F·2Q. n is left out if it is
    /// empty. It uses up slope, s and r.
    fn meet(&mut self, mut f: Frame, x: Run, n: Run, slope: Run, mut s: Run, r: Run) {
        let k = x.n;
        let squares = self.take(&mut f, k + 1);
        let y = squares.slice(0, k);
        self.add(slope.elem(k), s.elem(k), s.elem(k));
        self.sqr(squares, slope); // m², W = 4Q²
        if n.n == 0 {
            s = s.slice(0, k);
        }
        self.mul(s, s, squares.elem(k)); // W·s, C = W·Q
        self.sub(x, y, s.slice(0, k)); // X = m² − W·s
        if n.n == 0 {
            return;
        }
        self.mul(r, r, s.elem(k));
        self.sub(y, x, s.slice(0, k));
        self.add(y, y, x);
        self.mul(y, y, slope.slice(0, k));
        self.sub(n, y, r); // N = m·(2X − W·s) − C·r
    }

    /// Joins c ≥ 3 columns of four points T0 to T3 without a doubling. From the last column down it makes A = T0 + T2 and
    /// B = T1 + T3, and sets R ← (R + A) + (R + B) = 2R + A + B, or R = A + B at first (catalogue,
    /// column-4-prepared-31m8s). The rows of xs and ns have Ti of all columns; those of column j are over D[j], or over 1
    /// if D is empty. For the differences h0 and h1 of x in its two pairs, a column has p = h0·h1 and g = 2D·p. If z is the
    /// denominator so far, A and B come over F = g·z, and the last chord of the column before has brought R there: its
    /// cofactor was g. r gets (X, N, F², F³), N only if both. F is zero if a chord has met equal x. It uses up the points.
    pub fn two_sums(
        &mut self,
        mut f: Frame,
        [xs, ns]: [Run; 2],
        c: usize,
        D: Run,
        r: Run,
        both: bool,
    ) {
        let [h, m, p, g] = self.takes(&mut f, [2 * c, 2 * c, c, c]);
        let [first, slope, s, sums] = self.takes(&mut f, [4, 3, 3, 2]);
        let [x, n, e, X, Y, last] = self.takes(&mut f, [2, 2, 2, 2, 2, 4]); // Y: the N of R
        let (F, z, scaled) = (first.elem(3), r.elem(3), D.n > 0);
        let (low, high) = (
            [xs.slice(0, 2 * c), ns.slice(0, 2 * c)],
            [xs.slice(2 * c, 4 * c), ns.slice(2 * c, 4 * c)],
        );
        self.sub(h, low[0], high[0]);
        self.sub(m, high[1], low[1]);
        self.add(low[0], low[0], high[0]);
        self.add(low[1], low[1], high[1]);
        self.mul(p, h.slice(0, c), h.slice(c, 2 * c));
        self.mul(m.slice(0, c), m.slice(0, c), h.slice(c, 2 * c)); // the cofactors are h1·z and h0·z
        self.mul(m.slice(c, 2 * c), m.slice(c, 2 * c), h.slice(0, c));
        self.add(g, p, p);
        if scaled {
            self.mul(g, g, D);
        }
        for part in 0..3 {
            // the last column, a loop over those down to column 1, and column 0
            let (top, turns, end) = (part == 0, part == 1, part == 2);
            let j = if top { c - 1 } else { turns as usize };
            if turns {
                self.emit(REPEAT, c - 2, 0, 0, 0);
            }
            for i in 0..2 {
                self.fetch(first.elem(i), m.elem(i * c + j), turns);
                self.fetch(s.elem(i), xs.elem(i * c + j), turns);
                self.fetch(sums.elem(i), ns.elem(i * c + j), turns);
            }
            self.fetch(first.elem(2), p.elem(j), turns);
            if scaled {
                self.fetch(F, g.elem(j), turns);
            }
            if !top {
                self.mul(
                    first.slice(0, 3 + scaled as usize),
                    first.slice(0, 3 + scaled as usize),
                    z,
                );
            }
            if !scaled {
                self.add(F, first.elem(2), first.elem(2));
            }
            self.mov(s.elem(2), first.elem(2));
            self.meet(f, x, n, first.slice(0, 3), s, sums); // A, B

            if !top {
                self.sub(e, X, x);
                self.add(s.slice(0, 2), X, x);
                self.add(sums, Y, n);
                self.sub(n, n, Y);
                self.add(F, F, F);
                self.mul(s.elem(2), e.elem(0), e.elem(1));
                self.mul(slope.elem(0), n.elem(0), e.elem(1));
                self.mul(slope.elem(1), n.elem(1), e.elem(0));
                self.mul(F, F, s.elem(2));
                self.meet(f, x, n, slope, s, sums); // R + A, R + B
            }

            let y = r.slice(1, if end { 1 + both as usize } else { 2 });
            // last has s, Q, m, 2Q
            self.add(last.elem(0), x.elem(0), x.elem(1));
            self.sub(last.elem(1), x.elem(0), x.elem(1));
            self.sub(last.elem(2), n.elem(1), n.elem(0));
            if y.n > 0 {
                self.add(sums.elem(0), n.elem(0), n.elem(1));
            }
            self.add(F, F, F);
            self.mul(z, F, last.elem(1));
            if !end {
                self.fetch(F, g.elem(j - 1), turns);
                self.mul(last.slice(1, 3), last.slice(1, 3), F);
            }
            self.meet(
                f,
                r.elem(0),
                y,
                last.slice(2, 4),
                last.slice(0, 2),
                sums.elem(0),
            );
            if !end {
                self.mov(X, r.elem(0));
                self.mov(Y, r.elem(1));
            }
            if turns {
                self.emit(NEXT, 0, 0, 0, 0);
            }
        }
        self.sqr(r.elem(2), z);
        self.mul(z, z, r.elem(2));
    }
}
