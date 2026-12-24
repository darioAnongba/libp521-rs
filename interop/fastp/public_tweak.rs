// Included inside fastp's curve::public in the exported copy only.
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
