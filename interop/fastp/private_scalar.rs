// Included inside fastp's curve::public in the wallet and the standalone export.
const PREPARED_WORDS: usize = ONCE_WORDS + 4 * 9;
impl Extra<'_, 66> {
    /// Use the secret fixed-base path. No public comb sees this scalar.
    pub fn secret_point(&self, w: &mut Work, d: &Secret<66>) -> Result<Point<66>, Error> {
        self.of.public_key(w, d)
    }

    /// Write a + b (HD) or a + factor*b (Schnorr) modulo n.
    /// Inputs must be canonical. The optional factor is public.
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

    /// Public half of the signing self-check. Compute R + eP without
    /// taking a response scalar. Both points are validated by the caller.
    /// Ok(None) represents infinity, distinct from a backend error.
    pub fn public_rhs(
        &self,
        w: &mut Work,
        key: &Point<66>,
        r: &Point<66>,
        e: &[u8; 66],
    ) -> Result<Option<Point<66>>, Error> {
        self.schnorr_rhs(w, key, r, e, None)
    }

    /// Words in a public key table for the current backend.
    pub const SCHNORR_WORDS: usize = PREPARED_WORDS;

    /// Prepare a reusable table for a validated public key.
    pub fn prepare_schnorr(
        &self,
        w: &mut Work,
        key: &Point<66>,
    ) -> Result<[u64; PREPARED_WORDS], Error> {
        let mut table = [0; PREPARED_WORDS];
        self.of
            .comb_of(&mut w.p, ONCE, &mut table, key.words(), &[0; 32], false)?;
        // ONCE_KEY also reads START and SCALE. Store the four field
        // elements in canonical slots, independent of the lane layout.
        let p = &mut w.p;
        p.open(self.of.c.field, false);
        for (i, element) in [START.elem(0), START.elem(1), SCALE.elem(0), SCALE.elem(1)]
            .into_iter()
            .enumerate()
        {
            p.get(T0 + i, element);
        }
        p.emit(END, 0, 0, 0, 0);
        check(p.field.run(&p.op, &mut p.m, &[], (&[], &[]), &mut []))?;
        for i in 0..4 {
            put(&mut table, ONCE_WORDS + i * 9, &p.m.slot(T0 + i));
        }
        Ok(table)
    }

    /// Compute R + eP. A supplied table must belong to this curve and key.
    pub fn schnorr_rhs(
        &self,
        w: &mut Work,
        key: &Point<66>,
        r: &Point<66>,
        e: &[u8; 66],
        prepared: Option<&[u64; PREPARED_WORDS]>,
    ) -> Result<Option<Point<66>>, Error> {
        if *e == [0; 66] {
            return Ok(Some(*r));
        }
        let c = self.of;
        let table = if let Some(words) = prepared {
            let p = &mut w.p;
            c.c.memory(p);
            p.open(c.c.field, false);
            p.begin();
            for (i, element) in [START.elem(0), START.elem(1), SCALE.elem(0), SCALE.elem(1)]
                .into_iter()
                .enumerate()
            {
                p.m.set_slot(T0 + i, number(words, ONCE_WORDS + i * 9));
                p.set(element, T0 + i);
            }
            p.emit(END, 0, 0, 0, 0);
            check(p.field.run(&p.op, &mut p.m, &[], (&[], &[]), &mut []))?;
            &words[..ONCE_WORDS]
        } else {
            c.comb_of(&mut w.p, ONCE, &mut w.once, key.words(), &[0; 32], false)?;
            &w.once
        };
        let p = &mut w.p;
        let half = c.halved(e, &p.m.slot(HALF))?;
        p.m.set_slot(T1, half);
        c.step(ONCE_KEY, &mut p.m, table);

        // ONCE_KEY leaves eP in RESULT. Supply affine R as (X,2Y,1,1)
        // in SECOND and use the same join and exceptional cases as apart.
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
            c.step(ONCE_KEY, &mut p.m, table);
        }
        self.affine_result(w).map(Some)
    }
}
