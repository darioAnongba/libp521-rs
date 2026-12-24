// Included inside fastp's curve::public in the wallet and the standalone export.
// All inputs are public. The pinned comb consumes half-scalars and
// returns (X, 2Y, F², F³). Reuse its complete addition and affine output.
impl Extra<'_, 66> {
    /// Compute parent + tweak*G, rejecting invalid points, out-of-range
    /// scalars and infinity. This operation is variable time.
    pub fn add_public_tweak(
        &self,
        w: &mut Work,
        parent: &Point<66>,
        tweak: &[u8; 66],
    ) -> Result<Point<66>, Error> {
        let c = self.of;
        c.comb_of(&mut w.p, ONCE, &mut w.once, parent.words(), &[0; 32], false)?;
        let m = &mut w.p.m;
        let mut one = [0; 66];
        one[65] = 1;
        m.set_slot(T1, c.halved(&one, &m.slot(HALF))?);
        m.set_slot(T2, c.halved(tweak, &m.slot(HALF))?);
        // Same complete path as check_claim. Includes zero and doubling.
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

    /// Sum of two validated public points. Handle equal and opposite
    /// points before the mixed addition, which requires distinct x.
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
        // Each affine input is (X, 2Y, 1, 1) in the join program.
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

    fn affine_result(&self, w: &mut Work) -> Result<Point<66>, Error> {
        let c = self.of;
        // Emit just the affine conversion from Curve::public_key. The
        // reserved element range ends at FIRST. No secret or nonce slots.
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
