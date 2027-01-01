// Local bridge included inside fastp::curve::public for secp521r1 Schnorr
// signatures and optional protocol extensions. Upstream proof claims do not
// extend to this file.

/// Words required for compiled Schnorr verification programs.
pub const SCHNORR_WORDS: usize = 1536;

numbers!(usize, 0; S_ONCE43 S_VERIFY43 S_VERIFY43_SUM S_ONCE43_KEY S_PREPARED_BOTH S_PREPARED_BOTH_SUM S_ADD_AFFINE S_Y_PARITY S_GEN_MUL S_GEN_MUL_SUM S_ADD_SECOND S_PROGRAMS);

/// Compiled P-521 Schnorr verification programs bound to a [Curve] field layout.
pub struct Schnorr<'a> {
    programs: &'a [u64],
    start: [usize; S_PROGRAMS + 1],
    shape43: Shape,
    made43: usize,
}

fn shape43_for(field: &Field) -> Shape {
    let mut at = [0; 18];
    at[1] = 32 * field.entry;
    Shape {
        columns: 43,
        teeth: 6,
        count: 1,
        secret: true,
        sides: 1,
        once: true,
        offset: ZERO,
        at,
        join: FROM_START,
        shift: 0,
    }
}

/// Convert a 32-byte big-endian 256-bit integer into little-endian [Words].
fn words_from_be32(bytes: &[u8; 32]) -> Words {
    let mut w = [0u64; 9];
    for i in 0..4 {
        let off = 24 - 8 * i;
        w[i] = u64::from_be_bytes([
            bytes[off],
            bytes[off + 1],
            bytes[off + 2],
            bytes[off + 3],
            bytes[off + 4],
            bytes[off + 5],
            bytes[off + 6],
            bytes[off + 7],
        ]);
    }
    w
}

/// Signed-digit representation for `±e_odd` in a 6-tooth, 43-column comb
/// (`258` bits, start `2*P` contributing `+2^44*P`):
/// `u = (2^258 - 1 - 2^44 ± e_odd) / 2`.
///
/// Requires `e_odd` odd and `1 <= e_odd < 2^256`.
fn signs43(e_odd: &Words, negate_e: bool) -> Words {
    // 2^258 - 1 - 2^44
    let mut base = [u64::MAX, u64::MAX, u64::MAX, u64::MAX, 3, 0, 0, 0, 0];
    base[0] -= 1u64 << 44;
    let combined = if negate_e {
        sub(&base, e_odd).0
    } else {
        add(&base, e_odd)
    };
    shift_right(combined, 1)
}

impl Program {
    fn write_schnorr(
        &mut self,
        shapes: &[Shape; 4],
        s43: &Shape,
        words: &mut [u64],
    ) -> ([usize; S_PROGRAMS + 1], usize) {
        let ([public, _, once, alone], mut start) = (shapes, [0; S_PROGRAMS + 1]);

        // 0. Build the 6-tooth 43-column comb of P (215 doublings + 32-entry table).
        let made43 = self.new_comb(s43, &mut [], false);
        self.emit(END, 0, 0, 0, 0);

        // 1. Unprepared dual-comb s*G - e_odd*P (ALONE + 43-column ONCE43), keeping both X and N.
        start[S_VERIFY43] = self.save(words, start[S_ONCE43]);
        start[S_VERIFY43_SUM] =
            start[S_VERIFY43] + self.sum(alone, [T2, T1], RESULT, true, s43, true);
        self.get(T3, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        // 2. Single-point 43-column comb e_odd*P (for signing self-check / adaptor RHS).
        start[S_ONCE43_KEY] = self.save(words, start[S_VERIFY43]);
        self.sum(s43, [T1; 2], RESULT, true, s43, false);
        self.get(T3, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        // 3. Prepared dual-comb s*G - e*P using PUBLIC combs (8 columns total), keeping both X and N.
        start[S_PREPARED_BOTH] = self.save(words, start[S_ONCE43_KEY]);
        self.begin();
        start[S_PREPARED_BOTH_SUM] =
            start[S_PREPARED_BOTH] + self.sum(public, [T2, T1], RESULT, true, once, false);
        self.get(T3, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        // 4. Add affine point (T0, T1) as (X, 2Y, 1, 1) in SECOND to RESULT.
        start[S_ADD_AFFINE] = self.save(words, start[S_PREPARED_BOTH]);
        self.begin();
        self.set(SECOND.elem(0), T0);
        self.set(SECOND.elem(1), T1);
        self.add(SECOND.elem(1), SECOND.elem(1), SECOND.elem(1));
        self.mov(SECOND.slice(2, 4), UNITY);
        self.join_points();
        self.emit(END, 0, 0, 0, 0);

        // 5. Compute canonical affine y = N / (2 * F^3) into T1 via one public inversion.
        //    Only called after COMPARE confirms X == x_R * F^2 and F^2 != 0.
        start[S_Y_PARITY] = self.save(words, start[S_ADD_AFFINE]);
        self.add(SECOND.elem(0), RESULT.elem(3), RESULT.elem(3));
        self.get(T3, SECOND.elem(0));
        self.invert(T3, T3, P, true);
        self.set(SECOND.elem(0), T3);
        self.mul(SECOND.elem(1), RESULT.elem(1), SECOND.elem(0));
        self.get(T1, SECOND.elem(1));
        self.emit(END, 0, 0, 0, 0);

        // 6. Compute [2*T1]G using ALONE (8-column PUBLIC comb of G, 8 doublings).
        //    Moves the projective result into RESULT and reads F^2 into T3.
        start[S_GEN_MUL] = self.save(words, start[S_Y_PARITY]);
        self.begin();
        start[S_GEN_MUL_SUM] =
            start[S_GEN_MUL] + self.sum(alone, [T1; 2], SECOND, true, alone, false);
        self.mov(RESULT.slice(0, 4), SECOND.slice(0, 4));
        self.get(T3, RESULT.elem(2));
        self.emit(END, 0, 0, 0, 0);

        // 7. Add affine point (SECOND.elem(0)=x, SECOND.elem(1)=y) to RESULT.
        start[S_ADD_SECOND] = self.save(words, start[S_GEN_MUL]);
        self.add(SECOND.elem(1), SECOND.elem(1), SECOND.elem(1));
        self.mov(SECOND.slice(2, 4), UNITY);
        self.join_points();
        self.emit(END, 0, 0, 0, 0);

        start[S_PROGRAMS] = self.save(words, start[S_ADD_SECOND]);
        (start, made43)
    }
}

impl<'a> Curve<'a, 66> {
    /// Compile the P-521 Schnorr verification programs into `words` (at least [SCHNORR_WORDS]).
    pub fn schnorr(&self, words: &'a mut [u64], w: &mut Work) -> Result<Schnorr<'a>, Error> {
        check(words.len() >= SCHNORR_WORDS)?;
        let shape43 = shape43_for(&self.c.field);
        w.p.open(self.c.field, false);
        let (start, made43) = w.p.write_schnorr(&self.c.shapes, &shape43, words);
        Ok(Schnorr {
            programs: &words[..start[S_PROGRAMS]],
            start,
            shape43,
            made43,
        })
    }
}

impl Extra<'_, 66> {
    /// Decompress a single 67-byte SEC 1 compressed P-521 point using the scalar
    /// 9x58 Mersenne field (`crate::fastp::p521::P521`), avoiding 2-lane SIMD latency
    /// overhead on a single 519-squaring square root.
    pub fn decompress_one(&self, sec1: &[u8; 67]) -> Result<Point<66>, Error> {
        use crate::fastp::p521::P521 as F521;
        use crate::fastp::words::{Element, Entry};
        check(matches!(sec1[0], 2 | 3))?;
        let x_bytes: &[u8; 66] = sec1[1..].try_into().unwrap();
        let x_words = from_bytes(x_bytes);
        check(below(&x_words, &PARAMETERS[1][0]))?;

        let x = F521::set(&x_words);
        let x2 = F521::sqr(&x);
        let x2_m3 = F521::sub(&x2, &[3, 0, 0, 0, 0, 0, 0, 0, 0]);
        let x3_m3x = F521::mul(&x2_m3, &x);
        let b = F521::set(&PARAMETERS[1][2]);
        let rhs = F521::add(&x3_m3x, &b);

        let mut y = F521::sqr(&rhs);
        for _ in 1..519 {
            y = F521::sqr(&y);
        }
        let y2 = F521::sqr(&y);
        check(F521::canonical(&F521::sub(&y2, &rhs)) == [0; 9])?;

        let mut y_can = F521::canonical(&y);
        let want_odd = u64::from(sec1[0] & 1);
        if (y_can[0] & 1) != want_odd {
            y_can = F521::negate(&y_can, u64::MAX);
        }
        let y_words = F521::get(&y_can);
        Ok(Point([*x_bytes, to_bytes(&y_words)]))
    }

    /// Use the secret fixed-base path. No public comb sees this scalar.
    pub fn secret_point(&self, w: &mut Work, d: &Secret<66>) -> Result<Point<66>, Error> {
        self.of.public_key(w, d)
    }

    /// Write a + b or a + factor*b modulo n.
    /// Inputs must be canonical (`< n`). The optional factor is public.
    pub fn scalar_sum(
        &self,
        out: &mut Secret<66>,
        a: &Secret<66>,
        b: &Secret<66>,
        factor: Option<&[u8; 66]>,
    ) {
        let c = self.of;
        let mut x = from_bytes(&a.0);
        let mut y = from_bytes(&b.0);
        if let Some(e) = factor {
            // times divides by R. Lift the public challenge to eR first.
            let er = c.times(&from_bytes(e), &number(&c.c.constants, SLOT * RR));
            let mut product = c.times(&y, &er);
            wipe(&mut y);
            core::mem::swap(&mut product, &mut y);
        }
        let mut sum = plus(&x, &y, &number(&c.c.constants, SLOT * N));
        for (i, byte) in out.0.iter_mut().rev().enumerate() {
            *byte = (sum[i / 8] >> (8 * (i % 8))) as u8;
        }
        wipe(&mut x);
        wipe(&mut y);
        wipe(&mut sum);
    }

    /// Compute parent + tweak*G, rejecting invalid points, out-of-range
    /// scalars and infinity. Variable time.
    pub fn add_public_tweak(
        &self,
        w: &mut Work,
        parent: &Point<66>,
        tweak: &[u8; 66],
    ) -> Result<Point<66>, Error> {
        if *tweak == [0u8; 66] {
            return Ok(*parent);
        }
        let c = self.of;
        c.comb_of(&mut w.p, ONCE, &mut w.once, parent.words(), &[0; 32], false)?;
        let m = &mut w.p.m;
        let mut one = [0; 66];
        one[65] = 1;
        m.set_slot(T1, c.halved(&one, &m.slot(HALF))?);
        m.set_slot(T2, c.halved(tweak, &m.slot(HALF))?);
        c.apart(m, &w.once)?;
        self.affine_result(w)
    }

    /// Public scalar times a validated public point. Zero maps to infinity.
    pub fn public_multiple(
        &self,
        w: &mut Work,
        key: &Point<66>,
        e: &[u8; 66],
    ) -> Result<Option<Point<66>>, Error> {
        if *e == [0; 66] {
            return Ok(None);
        }
        let c = self.of;
        c.comb_of(&mut w.p, ONCE, &mut w.once, key.words(), &[0; 32], false)?;
        let m = &mut w.p.m;
        m.set_slot(T1, c.halved(e, &m.slot(HALF))?);
        c.step(ONCE_KEY, m, &w.once);
        self.affine_result(w).map(Some)
    }

    /// Sum of two validated public points. Handles equal and opposite points.
    pub fn public_add(
        &self,
        w: &mut Work,
        a: &Point<66>,
        b: &Point<66>,
    ) -> Result<Option<Point<66>>, Error> {
        if a.0[0] == b.0[0] {
            if a.0[1] != b.0[1] {
                return Ok(None);
            }
            let mut two = [0; 66];
            two[65] = 2;
            return self.public_multiple(w, a, &two);
        }
        let p = &mut w.p;
        let m = self.of.c.memory(p);
        let [x, y] = a.words();
        let [u, v] = b.words();
        m.set_slot(T0, x);
        m.set_slot(T1, y);
        m.set_slot(T2, u);
        m.set_slot(T3, v);
        p.open(self.of.c.field, false);
        p.begin();
        for (dst, x, y) in [(RESULT, T0, T1), (SECOND, T2, T3)] {
            p.set(dst.elem(0), x);
            p.set(dst.elem(1), y);
            p.add(dst.elem(1), dst.elem(1), dst.elem(1));
            p.mov(dst.slice(2, 4), UNITY);
        }
        p.join_points();
        p.emit(END, 0, 0, 0, 0);
        check(p.field.run(&p.op, &mut p.m, &[], (&[], &[]), &mut []))?;
        check(!is_zero(&p.m.slot(T3)))?;
        self.affine_result(w).map(Some)
    }

    /// Compute R + e*P for an arbitrary canonical scalar `e` (`< n`).
    pub fn public_rhs(
        &self,
        w: &mut Work,
        key: &Point<66>,
        r: &Point<66>,
        e: &[u8; 66],
    ) -> Result<Option<Point<66>>, Error> {
        if *e == [0; 66] {
            return Ok(Some(*r));
        }
        let c = self.of;
        c.comb_of(&mut w.p, ONCE, &mut w.once, key.words(), &[0; 32], false)?;
        let p = &mut w.p;
        let half = c.halved(e, &p.m.slot(HALF))?;
        p.m.set_slot(T1, half);
        c.step(ONCE_KEY, &mut p.m, &w.once);

        let [x, y] = r.words();
        p.m.set_slot(T0, x);
        p.m.set_slot(T1, y);
        p.open(c.c.field, false);
        p.begin();
        p.set(SECOND.elem(0), T0);
        p.set(SECOND.elem(1), T1);
        p.add(SECOND.elem(1), SECOND.elem(1), SECOND.elem(1));
        p.mov(SECOND.slice(2, 4), UNITY);
        p.join_points();
        p.emit(END, 0, 0, 0, 0);
        check(p.field.run(&p.op, &mut p.m, &[], (&[], &[]), &mut []))?;
        if is_zero(&p.m.slot(T3)) {
            if !is_zero(&p.m.slot(T2)) {
                return Ok(None);
            }
            p.m.set_slot(T1, plus(&half, &half, &p.m.slot(N)));
            c.step(ONCE_KEY, &mut p.m, &w.once);
        }
        self.affine_result(w).map(Some)
    }

    fn affine_result(&self, w: &mut Work) -> Result<Point<66>, Error> {
        let c = self.of;
        let p = &mut w.p;
        p.open(c.c.field, false);
        p.top = FIRST;
        p.coordinates(T0, false, true, false);
        p.store(true, 0);
        let mut out = [[0; 66]; 2];
        check(
            p.field
                .run(&p.op, &mut p.m, &[], (&[], &[]), out.as_flattened_mut()),
        )?;
        Ok(Point(out))
    }
}

impl Schnorr<'_> {
    fn step(&self, c: &Curve<'_, 66>, program: usize, m: &mut Memory, tables: &[u64]) {
        c.c.field
            .run(&self.programs[self.start[program]..], m, tables, (&[], &[]), &mut []);
        m.0[PACE] &= !COLD;
    }

    /// Check that `RESULT` (with nonzero `F^2`) matches `(x_r, y_r_odd)`.
    /// Returns `Ok(true)` on match, `Ok(false)` on mismatch, or `Err(Error)` if inconclusive (`F = 0`).
    fn check_result_xy(
        &self,
        c: &Curve<'_, 66>,
        m: &mut Memory,
        x_r: &Words,
        y_r_odd: bool,
    ) -> Result<bool, Error> {
        m.set_slot(T0, *x_r);
        c.step(COMPARE, m, &[]);
        if is_zero(&m.slot(T2)) {
            return Err(Error); // inconclusive: F == 0
        }
        if !is_zero(&m.slot(T3)) {
            return Ok(false); // X != x_R * F^2: reject with zero inversions
        }
        self.step(c, S_Y_PARITY, m, &[]);
        Ok(((m.slot(T1)[0] & 1) == 1) == y_r_odd)
    }

    /// Complete verification fallback (handles `s == 0`, `e == 0`, or exceptional `F == 0`).
    fn verify_complete(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        key: &Point<66>,
        x_r: &[u8; 66],
        y_r_odd: bool,
        s: &[u8; 66],
        e32: &[u8; 32],
    ) -> Result<(), Error> {
        let mut sec = [0u8; 67];
        sec[0] = 2 | u8::from(y_r_odd);
        sec[1..].copy_from_slice(x_r);
        let mut r = [Point([[0; 66]; 2])];
        extra.decompress(w, &mut r, &sec)?;
        let mut e66 = [0u8; 66];
        e66[34..].copy_from_slice(e32);
        if *s == [0u8; 66] {
            let rhs = extra.public_rhs(w, key, &r[0], &e66)?;
            return check(rhs.is_none());
        }
        let claim = Claim {
            key: *key,
            r: r[0],
            s: *s,
            h: e66,
        };
        extra.check_claim(w, &claim)
    }

    /// Verify a `bip-schnorr-secp521r1` equation `s*G == R + e*P` directly from
    /// validated `key`, `x_r < p`, `y_r_odd`, `s < n`, and 256-bit `e32`, using
    /// a 6-tooth 43-column comb for `P` and zero field square roots.
    pub fn verify_short(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        key: &Point<66>,
        x_r: &[u8; 66],
        y_r_odd: bool,
        s: &[u8; 66],
        e32: &[u8; 32],
    ) -> Result<(), Error> {
        let x_r_words = from_bytes(x_r);
        let c = extra.of;
        check(below(&x_r_words, &number(&c.c.constants, SLOT * P)))?;
        if *s == [0u8; 66] || *e32 == [0u8; 32] {
            return self.verify_complete(extra, w, key, x_r, y_r_odd, s, e32);
        }

        let m = c.c.memory(&mut w.p);
        let k1 = c.halved(s, &m.slot(HALF))?;
        let mut e_words = words_from_be32(e32);
        let e_is_even = (e_words[0] & 1) == 0;
        if e_is_even {
            e_words[0] |= 1;
        }
        let signs = signs43(&e_words, true);

        // Build the 43-column 6-tooth comb of P (215 doublings).
        c.enter(m, key.words(), &[0; 32])?;
        self.step(c, S_ONCE43, m, &[]);
        c.c.field.write_once(m, &self.shape43, &mut w.once, self.made43);

        // Compute s*G - e_odd*P (43 doublings).
        m.set_slot(T2, k1);
        m.set_slot(T1, signs);
        self.step(c, S_VERIFY43, m, &[]);
        pick(&c.c.field, m, &c.c.shapes[ALONE], (c.public, c.public));
        self.step(c, S_VERIFY43_SUM, m, &w.once);

        if is_zero(&m.slot(T3)) {
            return self.verify_complete(extra, w, key, x_r, y_r_odd, s, e32);
        }

        // If e was even, -(e + 1)*P + P = -e*P.
        if e_is_even {
            let [px, py] = key.words();
            m.set_slot(T0, px);
            m.set_slot(T1, py);
            self.step(c, S_ADD_AFFINE, m, &[]);
            if is_zero(&m.slot(T3)) {
                return self.verify_complete(extra, w, key, x_r, y_r_odd, s, e32);
            }
        }

        match self.check_result_xy(c, m, &x_r_words, y_r_odd) {
            Ok(true) => Ok(()),
            Ok(false) => Err(Error),
            Err(_) => self.verify_complete(extra, w, key, x_r, y_r_odd, s, e32),
        }
    }

    /// Verify a `bip-schnorr-secp521r1` equation using a prepared [Key] (`PUBLIC`
    /// 8-column dual comb: 8 doublings total, zero field square roots).
    pub fn verify_prepared_short(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        key: &Key<66, impl AsRef<[u64]>>,
        x_r: &[u8; 66],
        y_r_odd: bool,
        s: &[u8; 66],
        e32: &[u8; 32],
    ) -> Result<(), Error> {
        let c = extra.of;
        let tables = c.tables(&key.0, KEY_WORDS)?;
        let x_r_words = from_bytes(x_r);
        check(below(&x_r_words, &number(&c.c.constants, SLOT * P)))?;
        if *s == [0u8; 66] || *e32 == [0u8; 32] {
            return self.verify_complete(extra, w, &key.1, x_r, y_r_odd, s, e32);
        }

        let m = c.c.memory_for_tables(&mut w.p);
        c.c.pace_two_combs(m);
        let k1 = c.halved(s, &m.slot(HALF))?;
        let mut e66 = [0u8; 66];
        e66[34..].copy_from_slice(e32);
        let k2 = minus(&[0; 9], &c.halved(&e66, &m.slot(HALF))?, &m.slot(N));
        m.set_slot(T2, k1);
        m.set_slot(T1, k2);

        self.step(c, S_PREPARED_BOTH, m, &[]);
        pick(&c.c.field, m, &c.c.shapes[PUBLIC], (c.public, tables));
        self.step(c, S_PREPARED_BOTH_SUM, m, &[]);

        if is_zero(&m.slot(T3)) {
            return self.verify_complete(extra, w, &key.1, x_r, y_r_odd, s, e32);
        }

        match self.check_result_xy(c, m, &x_r_words, y_r_odd) {
            Ok(true) => Ok(()),
            Ok(false) => Err(Error),
            Err(_) => self.verify_complete(extra, w, &key.1, x_r, y_r_odd, s, e32),
        }
    }

    /// Compute `R + e*P` for a 256-bit public challenge `e32` without touching
    /// a secret response scalar `s`. Used by signing and pre-signing self-checks.
    pub fn rhs_short(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        key: &Point<66>,
        r: &Point<66>,
        e32: &[u8; 32],
    ) -> Result<Option<Point<66>>, Error> {
        if *e32 == [0u8; 32] {
            return Ok(Some(*r));
        }
        let c = extra.of;
        let m = c.c.memory(&mut w.p);
        let mut e_words = words_from_be32(e32);
        let e_is_even = (e_words[0] & 1) == 0;
        if e_is_even {
            e_words[0] |= 1;
        }
        let signs = signs43(&e_words, false);

        c.enter(m, key.words(), &[0; 32])?;
        self.step(c, S_ONCE43, m, &[]);
        c.c.field.write_once(m, &self.shape43, &mut w.once, self.made43);

        m.set_slot(T1, signs);
        self.step(c, S_ONCE43_KEY, m, &w.once);
        if is_zero(&m.slot(T3)) {
            let mut e66 = [0u8; 66];
            e66[34..].copy_from_slice(e32);
            return extra.public_rhs(w, key, r, &e66);
        }

        // If e was even, +(e + 1)*P + (-P) = +e*P.
        if e_is_even {
            let [px, py] = key.words();
            let neg_py = sub(&m.slot(P), &py).0;
            m.set_slot(T0, px);
            m.set_slot(T1, neg_py);
            self.step(c, S_ADD_AFFINE, m, &[]);
            if is_zero(&m.slot(T3)) {
                let mut e66 = [0u8; 66];
                e66[34..].copy_from_slice(e32);
                return extra.public_rhs(w, key, r, &e66);
            }
        }

        // Add R to e*P.
        let [rx, ry] = r.words();
        m.set_slot(T0, rx);
        m.set_slot(T1, ry);
        self.step(c, S_ADD_AFFINE, m, &[]);
        if is_zero(&m.slot(T3)) {
            if !is_zero(&m.slot(T2)) {
                return Ok(None); // R + e*P == O
            }
            let mut e66 = [0u8; 66];
            e66[34..].copy_from_slice(e32);
            return extra.public_rhs(w, key, r, &e66);
        }
        extra.affine_result(w).map(Some)
    }

    /// Compute `R + e*P` using a prepared [Key] (`PUBLIC` 8-column comb).
    /// Used by signing self-check when a key has already been prepared.
    pub fn rhs_prepared_short(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        key: &Key<66, impl AsRef<[u64]>>,
        r: &Point<66>,
        e32: &[u8; 32],
    ) -> Result<Option<Point<66>>, Error> {
        if *e32 == [0u8; 32] {
            return Ok(Some(*r));
        }
        let c = extra.of;
        let tables = c.tables(&key.0, KEY_WORDS)?;
        let m = c.c.memory_for_tables(&mut w.p);
        c.c.pace_two_combs(m);
        let mut one = [0u8; 66];
        one[65] = 1;
        let mut e66 = [0u8; 66];
        e66[34..].copy_from_slice(e32);
        let k1 = c.halved(&one, &m.slot(HALF))?;
        let k2 = c.halved(&e66, &m.slot(HALF))?;
        m.set_slot(T2, k1);
        m.set_slot(T1, k2);
        self.step(c, S_PREPARED_BOTH, m, &[]);
        pick(&c.c.field, m, &c.c.shapes[PUBLIC], (c.public, tables));
        self.step(c, S_PREPARED_BOTH_SUM, m, &[]);
        if is_zero(&m.slot(T3)) {
            return extra.public_rhs(w, &key.1, r, &e66);
        }

        // Subtract G.
        let [gx, gy] = generator::<66>();
        let neg_gy = sub(&m.slot(P), &gy).0;
        m.set_slot(T0, gx);
        m.set_slot(T1, neg_gy);
        self.step(c, S_ADD_AFFINE, m, &[]);
        if is_zero(&m.slot(T3)) {
            return extra.public_rhs(w, &key.1, r, &e66);
        }

        // Add R.
        let [rx, ry] = r.words();
        m.set_slot(T0, rx);
        m.set_slot(T1, ry);
        self.step(c, S_ADD_AFFINE, m, &[]);
        if is_zero(&m.slot(T3)) {
            if !is_zero(&m.slot(T2)) {
                return Ok(None);
            }
            return extra.public_rhs(w, &key.1, r, &e66);
        }
        extra.affine_result(w).map(Some)
    }

    /// Compute `[k]G` in affine coordinates using the 8-column `PUBLIC` comb of `G`.
    /// Returns `Ok(None)` if the incomplete addition hits `F == 0`.
    fn gen_mul_public(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        k: &Words,
    ) -> Result<Option<Point<66>>, Error> {
        let c = extra.of;
        let m = c.c.memory_for_tables(&mut w.p);
        let half = c.times(k, &m.slot(HALF));
        m.set_slot(T1, half);
        self.step(c, S_GEN_MUL, m, &[]);
        pick(&c.c.field, m, &c.c.shapes[ALONE], (c.public, c.public));
        self.step(c, S_GEN_MUL_SUM, m, &[]);
        if is_zero(&m.slot(T3)) {
            return Ok(None);
        }
        extra.affine_result(w).map(Some)
    }

    /// Batch-verify `bip-schnorr-secp521r1` claims (256-bit challenges `h < 2^256`)
    /// using positive odd 129-bit weights `w_i = 2*t_i + 1` and a 5-band (440-bit)
    /// multi-scalar comb.
    ///
    /// Compared to generic 6-band `Extra::check_claims`, computing `[k_G]G` once
    /// via the 8-column fixed-base comb of `G` and keeping `2 * sum(w_i * e_i) < 2^393`
    /// eliminates Band 5 (bits 440..527) across every key row and skips VM-based
    /// `RANGE`/`WEIGH`/`SIGNS` passes. Falls back to `Extra::check_claims` if any
    /// claim has `h >= 2^256`, or `one_by_one` on any exceptional point collision.
    pub fn check_claims_short(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        room: &mut [u64],
        claims: &[Claim<66>],
        random: &[[u8; 16]],
    ) -> Result<(), Error> {
        check(room.len() >= ROOM_WORDS)?;
        check(random.len() == claims.len())?;
        if claims.is_empty() {
            return Ok(());
        }
        // Only handle 256-bit challenges; delegate wider challenges to generic check_claims.
        if claims.iter().any(|cl| cl.h[..34] != [0u8; 34]) {
            return extra.check_claims(w, room, claims, random);
        }
        self.short_groups(extra, w, room, claims, random, [0, claims.len().div_ceil(GROUP)])
    }

    fn short_groups(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        room: &mut [u64],
        claims: &[Claim<66>],
        random: &[[u8; 16]],
        [from, to]: [usize; 2],
    ) -> Result<(), Error> {
        if to - from > 1 {
            self.short_groups(extra, w, room, claims, random, [from, from + (to - from) / 2])?;
            return self.short_groups(extra, w, room, claims, random, [from + (to - from) / 2, to]);
        }
        let (at, end) = (group_at(claims.len(), from), group_at(claims.len(), to));
        let outcome = self.short_group(extra, w, room, &claims[at..end], &random[at..end]);
        if outcome == Unknown {
            return extra.one_by_one(w, &claims[at..end]);
        }
        check(outcome == Same)
    }

    fn short_group(
        &self,
        extra: &Extra<'_, 66>,
        w: &mut Work,
        tables: &mut [u64],
        claims: &[Claim<66>],
        random: &[[u8; 16]],
    ) -> Outcome {
        const SHORT_BANDS: usize = 5; // 5 * 88 = 440 bits > 392-bit max sum(w_i * e_i)
        let count = claims.len();
        let c = extra.of;
        let p_mod = number(&c.c.constants, SLOT * P);
        let n_mod = number(&c.c.constants, SLOT * N);
        let rr = number(&c.c.constants, SLOT * RR);

        // 1. Validate ranges, deduplicate keys, and accumulate H_j = sum(w_i * e_i)
        //    and s_acc = sum(w_i * s_i * R^-1) mod n in native integer arithmetic.
        let mut keys = 0usize;
        let mut first = [0usize; GROUP];
        let mut h_acc = [[0u64; 7]; GROUP];
        let mut s_acc = [0u64; 9];

        for i in 0..count {
            let cl = &claims[i];
            let s_words = from_bytes(&cl.s);
            if !below(&from_bytes(&cl.key.0[0]), &p_mod)
                || !below(&from_bytes(&cl.key.0[1]), &p_mod)
                || !below(&from_bytes(&cl.r.0[0]), &p_mod)
                || !below(&from_bytes(&cl.r.0[1]), &p_mod)
                || !below(&s_words, &n_mod)
            {
                return Different;
            }
            let mut j = 0;
            while j < keys && claims[first[j]].key != cl.key {
                j += 1;
            }
            if j == keys {
                first[j] = i;
                keys += 1;
            }

            // Positive odd weight w_i = 2 * t_i + 1 in [1, 2^129 - 1].
            let t = u128::from_be_bytes(random[i]);
            let w_limbs = [((t as u64) << 1) | 1, (t >> 63) as u64, (t >> 127) as u64];

            // Exact unsigned H_j += w_i * e_i (3 x 4 limbs into 7 limbs, max < 2^392).
            let e_be: &[u8; 32] = cl.h[34..].try_into().unwrap();
            let e_w = words_from_be32(e_be);
            for a in 0..3 {
                let wa = w_limbs[a] as u128;
                let mut carry = 0u128;
                for b in 0..4 {
                    let prod = wa * (e_w[b] as u128) + (h_acc[j][a + b] as u128) + carry;
                    h_acc[j][a + b] = prod as u64;
                    carry = prod >> 64;
                }
                let mut idx = a + 4;
                while carry != 0 {
                    let sum = (h_acc[j][idx] as u128) + carry;
                    h_acc[j][idx] = sum as u64;
                    carry = sum >> 64;
                    idx += 1;
                }
            }

            // Accumulate s_acc += s_i * w_i * R^-1 mod n.
            let mut w_words = [0u64; 9];
            w_words[0] = w_limbs[0];
            w_words[1] = w_limbs[1];
            w_words[2] = w_limbs[2];
            let prod = c.times(&s_words, &w_words);
            s_acc = plus(&s_acc, &prod, &n_mod);
        }

        // k_G = (2 * sum(w_i * s_i) + 2^441) mod n (compensating for start = 2*G doubled 440 times).
        let sum_ws = c.times(&s_acc, &rr);
        let two_sum_ws = plus(&sum_ws, &sum_ws, &n_mod);
        let k_g = plus(&two_sum_ws, &power(441), &n_mod);
        if is_zero(&k_g) {
            return Unknown;
        }

        // 2. Compute affine Q_G = [k_G]G via the 8-column PUBLIC comb of G.
        let q_g = match self.gen_mul_public(extra, w, &k_g) {
            Ok(Some(pt)) => pt.words(),
            _ => return Unknown,
        };

        // 3. Encode signed-digit bit arrays for 5 bands (keys) and 2 bands (R points).
        //    Each tooth contributes (2*val - 1)*T from the comb plus +1*T from tables[r][63].
        let rows = keys.div_ceil(7);
        let r_rows = count.div_ceil(7);
        let all = rows + r_rows;
        let mut signs = [[0u8; 66]; 2 * (GROUP + 1)];

        for j in 0..7 * rows {
            if j < keys && h_acc[j] != [0u64; 7] {
                let mut hm1 = h_acc[j];
                // Subtract 1 from nonzero 448-bit unsigned integer.
                for limb in &mut hm1 {
                    let (v, borrow) = limb.overflowing_sub(1);
                    *limb = v;
                    if !borrow {
                        break;
                    }
                }
                // Write 54 big-endian bytes of hm1 (< 2^392) into signs[j][12..66], bit 439 = 1.
                signs[j][11] = 0x80;
                for byte_idx in 0..54 {
                    let limb = byte_idx / 8;
                    let shift = (byte_idx % 8) * 8;
                    signs[j][65 - byte_idx] = (hm1[limb] >> shift) as u8;
                }
            } else {
                // Spare tooth or zero challenge sum: bits = 2^439 - 1 -> -1 + 1 = 0.
                signs[j][11] = 0x7f;
                signs[j][12..66].fill(0xff);
            }
        }

        for i in 0..7 * r_rows {
            let slot = 7 * rows + i;
            if i < count {
                let t = u128::from_be_bytes(random[i]);
                // bits = 2^175 + 2*t -> comb gives (4*t + 1) = (2*w_i - 1); +1 gives 2*w_i.
                signs[slot][44] = 0x80;
                signs[slot][49] = (t >> 127) as u8;
                signs[slot][50..66].copy_from_slice(&(t << 1).to_be_bytes());
            } else {
                // Spare tooth: bits = 2^175 - 1 -> -1 + 1 = 0.
                signs[slot][44] = 0x7f;
                signs[slot][45..66].fill(0xff);
            }
        }

        // 4. Build 64-entry tables for all key and R rows (HEADS also checks every tooth on-curve).
        let f = &extra.plan.f;
        let g = side(f);
        let m = c.c.memory(&mut w.p);
        let wide = !m.0[PACE] & widened(m);
        m.0[PACE] |= wide;
        extra.step(OPEN, m, &[]);

        let tooth_point = |idx: usize| -> Point<66> {
            if idx < keys {
                claims[first[idx]].key
            } else if idx >= 7 * rows && idx - 7 * rows < count {
                claims[idx - 7 * rows].r
            } else {
                spare(idx % 7 + 1).r
            }
        };

        for block in 0..all.div_ceil(g) {
            let i = g * block;
            let n_tables = g.min(all - i);
            let mut bytes = [[0u8; APART]; 4 * 7 * 2];
            for j in 0..7 * g {
                let pt = tooth_point(7 * i + j);
                bytes[2 * j][..66].copy_from_slice(&pt.0[0]);
                bytes[2 * j + 1][..66].copy_from_slice(&pt.0[1]);
            }
            m.set_slot(T3, extra.plan.b);
            extra.call(HEADS, m, &[], (bytes.as_flattened(), &[]), &mut []);
            for j in 0..(ENTRIES * n_tables).div_ceil(band(f)) {
                let n = band(f).min(ENTRIES * g - band(f) * j);
                extra.step(TABLES + j, m, &[]);
                f.table(
                    m,
                    part(f, SUM_X, n),
                    part(f, SUM_Y, n),
                    tables,
                    ENTRIES * i + band(f) * j,
                    0,
                    false,
                );
            }
        }

        // 5. Run 5 bands (below = 4..0) starting from RESULT = 2*G.
        let kept = &c.c.shapes[PUBLIC];
        let start = &c.public[kept.at[kept.count]..];
        m.0[DIGITS_AT] = 0;
        f.pick(m, RESULT.elem(0), RESULT.elem(1), start, 1, 0);
        for j in 0..SHORT_BANDS {
            let below = SHORT_BANDS - 1 - j;
            for i in 0..if below < WEIGHT_BANDS { all } else { rows } {
                extra.plan.columns(extra.programs, m, tables, &signs, i, band(f) / 8 * below);
                if i > 0 {
                    extra.step(ROW, m, &[]);
                }
            }
            m.0[PACE] ^= wide;
            extra.step(JOIN, m, &[]);
            m.0[PACE] ^= wide;
        }
        m.0[PACE] ^= wide;
        extra.step(CLOSE, m, &[]);

        if !is_zero(&m.slot(T0)) {
            return Different;
        }
        if is_zero(&m.slot(T1)) {
            return Unknown;
        }

        // 6. Add the +1 residual (entry 63 = +T6+T5+T4+T3+T2+T1+T0) for every row.
        m.0[DIGITS_AT] = 0;
        for r in 0..all {
            f.pick(
                m,
                SECOND.elem(0),
                SECOND.elem(1),
                &tables[(r * ENTRIES + 63) * f.entry..],
                1,
                0,
            );
            self.step(c, S_ADD_SECOND, m, &[]);
            if is_zero(&m.slot(T3)) {
                return Unknown;
            }
        }

        // 7. Compare RESULT against Q_G = [k_G]G.
        extra.equal_to(m, q_g)
    }
}
