//! The group law, written once for both curves on runs of field elements. A point (x, y) "over F" is stored as
//! (X, N) = (x·F², 2y·F³): points over one F are affine points of an isomorphic curve, and the chord formula, which reads
//! no coefficient, adds them there (note, chapter 3). It needs only mul, sqr, add, sub, mov and take.
#![allow(non_snake_case)] // the names of the note
use crate::fastp::{
    comb::*,
    machine::{ADD, LESS, MINUS, PLUS, Run},
    modulus::array,
};

impl Program {
    /// Takes the h[i] with the same i modulo q.n as a group. It sets q to the products of the groups, and l[i] to the
    /// product of the others in the group of h[i], in 3m − 5 products for m ≥ 2 elements: Montgomery's trick without its
    /// inversion (chapter 3).
    pub fn cofactors(&mut self, mut f: Frame, l: Run, q: Run, h: Run) {
        let k = h.n / (2 * q.n) * q.n;
        let rest = h.n - k; // the elements from k to rest are left over
        let (lo, hi) = (h.slice(0, k), h.slice(rest, h.n));
        if h.n == 2 * q.n {
            self.mul(q, lo, hi);
            self.mov(l.slice(0, k), hi);
            return self.mov(l.slice(k, h.n), lo);
        }
        let [pairs, others] = self.takes(&mut f, [rest; 2]);
        self.mul(pairs.slice(0, k), lo, hi);
        self.mov(pairs.slice(k, rest), h.slice(k, rest));
        self.cofactors(f, others, q, pairs);
        self.mul(l.slice(0, k), others.slice(0, k), hi);
        self.mov(l.slice(k, rest), others.slice(k, rest));
        self.mul(l.slice(rest, h.n), others.slice(0, k), lo);
    }

    /// Takes two or more points as plane_leave leaves them, (x[i], n[i]·z[i]²) over z[i]/3. It brings them over F, the
    /// product of the z[i], and sets q = (F², F³). It uses up z.
    pub fn common(&mut self, mut f: Frame, x: Run, n: Run, z: Run, q: Run) {
        let (l, F2, F3, k) = (self.take(&mut f, x.n), q.elem(0), q.elem(1), z.elem(0));
        self.cofactors(f, l, F3, z);
        self.add(z, l, l);
        self.add(l, l, z); // l = F/(z/3)
        self.sqr(F2, F3);
        self.mul(F3, F3, F2);
        self.sqr(z, l);
        self.mul(x, x, z);
        self.mul(n, n, l);
        self.add(k, F2, F2);
        self.add(k, k, F2);
        self.sub(k, k, NOUGHT); // carries
        self.add(l.elem(0), k, k);
        self.add(k, k, l.elem(0)); // (z·l)² = 9F²
        self.mul(n, n, k);
    }

    /// Is level and last_level, the latter if over is not empty. It is the chord from its midpoint for inputs that hold
    /// 2y (chapter 3, sum and tree-4): for one pair, with h = x1 − x2, m = n2 − n1, W = 4h² and s = x1 + x2, the sum is
    /// X = m² − W·s and N = m·(2X − W·s) − W·h·(n1 + n2), over F·2h. g divides the lengths of all runs. Single products
    /// stand behind the runs that have a factor in common with them, so that a field with lanes makes them in one call.
    fn chords(
        &mut self,
        mut f: Frame,
        [x1, n1, x2, n2]: [Run; 4],
        [zx, zn]: [Run; 2],
        g: usize,
        over: Run,
        z: Run,
    ) -> Run {
        let (k, w, e) = (x2.n, x1.n, zx.n);
        let fused = self.has_chord() && w == k && k % 4 == 0 && (g == 1 || g % 4 == 0);
        let [mD, sQZ, rZ] = self.takes(&mut f, [w + g, k + g + e, if fused { 0 } else { w + e }]);
        let (m, d, s, q, r) = (
            mD.slice(0, w),
            mD.slice(w, w + g),
            sQZ.slice(0, k),
            sQZ.slice(k, k + g),
            run(rZ.at, w),
        );
        let (h, l) = (m.slice(0, k), s);
        // Q is the product of the differences h in a group, and l that of the others, so that m·l is minus the slope over
        // D = 2Q. In a last level F is the product of all over[i]·2h[i], and l that of the others.
        self.linear(LESS, h, x1.slice(0, k), x2);
        if over.n > 0 {
            self.mul(over, over, h);
            self.add(over, over, over);
            self.cofactors(f, l, z.elem(1), over);
            self.mul(q, h, l);
            self.sqr(z.elem(0), z.elem(1));
            self.mul(z.elem(1), z.elem(1), z.elem(0));
        } else if k > g {
            self.cofactors(f, l, q, h);
        } else {
            self.mov(q, h);
        }
        self.add(d, q, q);
        let sum = if over.n > 0 || k > g { PLUS } else { ADD }; // m is squared: with a cofactor, or carried
        self.linear(sum + 1, m.slice(0, k), n2, n1.slice(0, k));
        if !fused {
            self.linear(sum, r.slice(0, k), n1.slice(0, k), n2);
        }
        if w > k {
            // the same for −n2
            self.linear(MINUS, r.slice(k, w), n1.slice(0, k), n2);
            self.mov(m.slice(k, w), NOUGHT);
            self.linear(sum + 1, m.slice(k, w), m.slice(k, w), r.slice(0, k));
        }
        if over.n > 0 || k > g {
            self.mul(m, m, l);
        }
        if fused {
            // CHORD makes s, r and what follows from them
            let W = self.take(&mut f, g);
            self.sqr(W, d);
            self.mul(q, q, W);
            self.mul(zx, zx, W);
            self.add(zn, zn, zn);
            self.mul(zn, zn, q);
            self.chord([x1, n1, x2, n2], m, W, q);
            return d;
        }
        self.linear(PLUS, s, x1.slice(0, k), x2);
        self.mov(sQZ.slice(k + g, k + g + e), zx);
        self.add(rZ.slice(w, w + e), zn, zn);
        let mW = self.take(&mut f, w + g);
        self.sqr(mW, mD); // m², W = D²
        self.mul(sQZ, sQZ, mW.slice(w, w + g)); // W·s, C = W·Q, F²·D²
        self.mul(rZ, rZ, q); // C·r, F³·D³, since C took the place of Q
        for half in 0..w / k {
            let (from, to) = (half * k, half * k + k);
            self.sub(x1.slice(from, to), mW.slice(from, to), s); // X = m² − W·s
            self.linear(LESS, mW.slice(from, to), x1.slice(from, to), s);
        }
        self.linear(PLUS, mW.slice(0, w), mW.slice(0, w), x1);
        self.mul(m, mW.slice(0, w), m);
        self.sub(n1, m, r); // N = m·(2X − W·s) − C·r
        self.mov(zx, sQZ.slice(k + g, k + g + e));
        self.mov(zn, rZ.slice(w, w + e));
        d
    }

    /// Adds the points (x2[i], n2[i]) to (x1[i], n1[i]), and uses up x2 and n2. If x1 and n1 are twice as long, their
    /// second halves get the differences. The pairs with the same i modulo g are a group. If those of group j are over
    /// F, their sums are over F·d[j] for the d returned, which lasts until f hands out elements again. If a pair has
    /// equal x, d[j] is zero. Further points (zx[i], zn[i]) of the groups, or (F², F³), are brought over F·d too.
    pub fn level(&mut self, f: Frame, pairs: [Run; 4], further: [Run; 2], g: usize) -> Run {
        self.chords(f, pairs, further, g, NONE, NONE)
    }

    /// Adds two or more pairs, each over its own over[i]. The sums are over one F, and z = (F², F³). It uses up over.
    pub fn last_level(&mut self, f: Frame, pairs: [Run; 4], over: Run, z: Run) {
        self.chords(f, pairs, [NONE; 2], over.n, over, z);
    }

    /// Adds and subtracts teeth: (x, n) begins with g points, and (tx, tn) with rows of g teeth. Row v doubles the
    /// points, so that those from place g·j on have taken off row v if j has bit v, and else added it. All points are
    /// over one F, and what stands behind the rows, points or (F², F³), follows it. It uses up the rows.
    pub fn grow(&mut self, mut f: Frame, [x, n, tx, tn]: [Run; 4], g: usize, rows: usize) {
        let [x2, n2] = self.takes(&mut f, [x.n / 2; 2]);
        for v in 0..rows {
            let (k, next) = (g << v, g * (v + 1));
            self.mov(x2.slice(0, k), tx.slice(g * v, next));
            self.mov(n2.slice(0, k), tn.slice(g * v, next));
            let pairs = [
                x.slice(0, 2 * k),
                n.slice(0, 2 * k),
                x2.slice(0, k),
                n2.slice(0, k),
            ];
            self.level(f, pairs, [tx.slice(next, tx.n), tn.slice(next, tn.n)], 1);
        }
    }

    /// Sets R ← 2R + T by the parabola through R, R and T (catalogue, step-5r4). R = (X, N) is over F, then over F·E, and
    /// T = (x, n) over 1. The state s is (F², F³, X, w, b), where b = x·F² looks ahead to T, and N = w − m·F³ still lacks
    /// its term in the n of the step before, m. t holds x, n, m and v, the x of the next step. If R = T or 2R = −T, F
    /// becomes zero.
    pub fn step(&mut self, mut f: Frame, s: Run, t: Run) {
        let ([z, e, X, w, b], [x, n, m, v]) = (array(|i| s.elem(i)), array(|i| t.elem(i)));
        let [h, H, N, r, I, E, EE, d, j, k] = self.takes(&mut f, [1; 10]);
        self.sub(h, b, X);
        self.add(H, b, X);
        self.add(H, H, X); // H = h + 3X

        self.mul(N, m, e);
        self.mul(r, n, e);
        self.sqr(I, h);
        self.sub(N, w, N);
        self.sub(r, r, N);
        self.add(I, I, I); // I = 2h²

        self.mul(H, H, I);
        self.mul(d, N, h);
        self.sqr(E, r);
        self.add(H, H, H);
        self.sub(E, E, H); // E = r² − 4h²·(h + 3X), zero for R = T (h = r = 0) and for R + T = −R
        self.add(d, d, d); // d = 2N·h

        self.mul(k, r, E);
        self.mul(j, d, I);
        self.sqr(EE, E);
        self.add(k, k, j); // k = r·E + d·I
        self.add(j, j, k); // j = k + d·I
        self.add(k, k, k);

        self.mul(j, j, N);
        self.mul(z, z, EE);
        self.add(j, j, j);
        self.add(j, j, EE);

        self.mul(w, k, j); // w = 2k·(2j·N + E²)
        self.mul(d, k, d);
        self.mul(E, E, EE);
        self.mul(X, x, z);
        self.mul(e, e, E);
        self.mul(b, v, z);
        self.add(X, X, d); // X = x·F² + 2k·d, over the new F
    }

    /// Doubles the state p = (σ, η, t, H) in the slope plane, where w = H − σ and e = w − t, in two rounds of four
    /// products (chapter 2, plane-dbl-w-4m4s). The four elements behind p are scratch.
    pub fn plane_double(&mut self, p: Run) {
        let [s, eta, t, h, ee, g, u, tt] = array(|i| p.elem(i));
        self.sub(u, h, s);
        self.sub(ee, u, t);
        self.sqr(tt, t);
        self.sqr(u, u);
        self.mul(g, s, ee); // G = σ·e
        self.sqr(ee, ee);
        self.sub(u, g, u); // G − w²
        self.mul(h, tt, u);
        self.mul(s, ee, g);
        self.mul(eta, eta, u);
        self.sqr(t, u);
    }

    /// Sets p to the state of the affine point xn = (x, n), on a curve with a = −3 (plane-entry-6m5s), with η six times
    /// as large, in four rounds of products. It sets off = n² − 4·(x³ − 3x), which is 4b on the curve.
    pub fn plane_enter(&mut self, mut f: Frame, p: Run, xn: Run, off: Run) {
        let [u, v, LD] = self.takes(&mut f, [4, 4, 2]);
        let (x, n, L, D) = (xn.elem(0), xn.elem(1), LD.elem(0), LD.elem(1));
        let ([u0, u1, u2, u3], [v0, v1, v2, v3]) = (array(|i| u.elem(i)), array(|i| v.elem(i)));
        self.sqr(u.slice(0, 2), xn.slice(0, 2)); // x², g = n²

        self.sub(u0, u0, UNITY);
        self.add(u2, u0, u0);
        self.add(u2, u2, u0); // L = 3x² − 3
        self.sub(u0, u0, UNITY);
        self.sub(u0, u0, UNITY);
        self.mov(u3, u1);
        self.mov(off, u1);
        self.mov(L, u2);
        self.mov(v.slice(0, 3), u.slice(0, 3));
        self.mov(v0, x);
        self.add(v3, x, x);
        self.add(v3, v3, x);
        self.mul(u, u, v); // x³ − 3x, g², L², 3g·x

        self.add(u0, u0, u0);
        self.sub(off, off, u0);
        self.sub(off, off, u0);
        self.sub(D, u3, u2); // D = 3g·x − L²
        self.mov(v0, D);
        self.mul(LD, LD, v0); // L·D, D²

        self.add(L, L, L);
        self.sub(v2, L, u1); // r = 2L·D − g²
        self.mov(v3, v2);
        self.add(v1, v2, v2);
        self.mov(u3, u1);
        self.mov(u0, D);
        self.add(u1, n, n);
        self.add(u1, u1, n);
        self.mov(u2, v2);
        self.mul(p, u, v); // D³, 6n·r, r², H = g²·r
    }

    /// Turns the states (σ, η, t, H) = (n[i], z[i], x[i], h[i]) into points (x[i], n[i]·z[i]²) over z[i]/3, for a = −3
    /// (chapter 2, plane-exit-point-7m4s, with the factors 3 and 216 moved).
    pub fn plane_leave(&mut self, mut f: Frame, [x, n, z, h]: [Run; 4]) {
        let l = self.take(&mut f, x.n);
        self.add(l, h, x); // l = σ + e + 2t = H + t
        self.mul(x, x, n);
        self.mul(n, n, z);
        self.sqr(z, z);
        self.mul(z, z, n); // Z = η³·σ
        self.add(x, x, x);
        self.add(x, x, x); // v = 4σ·t
        self.mul(n, h, x); // b = v·H
        self.sqr(h, l);
        self.add(x, x, h); // u = l² + v
        self.mul(l, l, n);
        self.add(h, l, l);
        self.add(l, h, l);
        self.add(l, l, l);
        self.sqr(h, x);
        self.sub(h, h, l);
        self.mul(h, h, x);
        self.add(x, h, h);
        self.add(x, x, h); // X = 3u·(u² − 6l·b)
        self.add(n, n, n); // N = 2b·Z², of which common makes the last product
    }
}
