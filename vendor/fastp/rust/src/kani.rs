//! What Kani decides for all inputs of the sizes given, on the portable code with other.rs and Rust's own core library,
//! with its checks of panics, overflow and bounds (make check-kani).
use super::*;
use crate::words::{Element, Entry};
use crate::{p384::P384, p521::P521};

const MOST: u64 = (1 << 58) + (1 << 14);

fn limbs(weight: u64) -> [u64; 9] {
    let a: [u64; 9] = kani::any();
    (0..9).for_each(|i| kani::assume(a[i] <= (weight * MOST) >> (i / 8)));
    a
}

fn plus(mut a: [u64; 10], b: [u64; 10]) -> [u64; 10] {
    let mut c = 0;
    for i in 0..10 {
        c = (c >> 64) + a[i] as u128 + b[i] as u128;
        a[i] = c as u64;
    }
    a
}

/// The residue of a + b modulo 2^521 − 1, without the crate.
fn residue(a: [u64; 9], b: [u64; 9]) -> [u64; 10] {
    let mut x = [0; 10];
    for i in 0..9 {
        let (mut y, wide) = ([0; 10], ((a[i] + b[i]) as u128) << (58 * i % 64));
        (y[58 * i / 64], y[58 * i / 64 + 1]) = (wide as u64, (wide >> 64) as u64);
        x = plus(x, y);
    }
    for _ in 0..2 {
        let high = x[8] >> 9 | x[9] << 55;
        (x[8], x[9]) = (x[8] & 511, 0);
        x = plus(x, [high, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    }
    let next = plus(x, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    if next[8] >> 9 == 1 {
        [0; 10]
    } else {
        x
    }
}

macro_rules! proofs {
    ($($name:ident $unwind:literal $body:block)*) => { $(#[kani::proof] #[kani::unwind($unwind)] fn $name() $body)* };
}
proofs! {
    p521_get 11 {
        let x = limbs(7);
        let i = kani::any_where(|&i: &usize| i < 9);
        assert!(P521::get(&x)[i] == residue(x, [0; 9])[i]);
    }
    p521_sub 11 {
        let (x, y) = (limbs(7), limbs(7));
        let z = P521::sub(&x, &y);
        let i = kani::any_where(|&i: &usize| i < 9);
        assert!(z[i] <= MOST >> (i / 8) && residue(z, y)[i] == residue(x, [0; 9])[i]);
    }
    p521_rest 11 {
        P521::add(&limbs(3), &limbs(4));
        P521::negate(&P521::set(&kani::any()), kani::any());
    }
    p384_total 14 {
        let (x, y) = kani::any();
        (P384::add(&x, &y), P384::sub(&x, &y), P384::negate(&x, kani::any()), P384::get(&P384::set(&kani::any())));
    }
    p384_mul_total 14 {
        P384::mul(&kani::any(), &kani::any());
    }
    carries 2 {
        let (x, y, carry): (u64, u64, bool) = kani::any();
        let (mut c, mut b) = (carry as u64, carry as u64);
        let (s, d) = (crate::arch::adc(x, y, &mut c), crate::arch::sbb(x, y, &mut b));
        assert!(s as u128 + ((c as u128) << 64) == x as u128 + y as u128 + carry as u128);
        assert!(d as u128 + y as u128 + carry as u128 == x as u128 + ((b as u128) << 64));
    }
    ranges 74 {
        let (x, m): (Words, Words) = kani::any();
        let below = x.iter().rev().lt(m.iter().rev());
        assert!(in_range(&x, &m) == (below && x != [0; 9]) as u64 && sub(&x, &m).1 == below as u64);
        assert!(reduce(&x, &m) == if below { x } else { sub(&x, &m).0 });
    }
    inverse_one_pass 32 {
        inverse(&kani::any(), &kani::any::<[u64; 40]>(), 9, 1, kani::any());
    }
    all_digits 18 {
        digits(&mut Memory([0; MEMORY]), 0, &kani::any(), 8, 0, 7);
    }
    strings 74 {
        let (b, i): ([u8; 72], _) = (kani::any(), kani::any_where(|&i: &usize| i < 72));
        for n in [0, 1, 8, 9, 48, 65, 66, 72] {
            assert!((from_bytes(&b[..n])[i / 8] >> (i % 8 * 8)) as u8 == if i < n { b[n - 1 - i] } else { 0 });
            assert!(Point::<33>::try_from(&b[..n]).is_ok_and(|p| p.as_ref() == &b[..n]) == (n == 66));
        }
    }
    load_and_store 2100 {
        let (d, mut out): ([u8; 66], _) = (kani::any(), [0; 66]);
        let program = [LOAD | 66 << 8 | ((SLOT * T0) << 16) as u64, STORE | 66 << 8 | ((SLOT * T0) << 32) as u64, END];
        Field::choose(521, Cpu(0)).run(&program, &mut Memory([0; MEMORY]), &[], (&d, &[]), &mut out);
        assert!(out == d);
    }
    choice 2 {
        let (cpu, wide): (u32, bool) = kani::any();
        let kept = Cpu(cpu).only(0).prefer(kani::any());
        assert!(kept.0 & (Cpu::IFMA | Cpu::MULX | Cpu::A64 | Cpu::SVE2) == 0); // without assembly, choose cannot show it
        let f = Field::choose(if wide { 521 } else { 384 }, kept);
        assert!(f.kind == if wide { Kind::P521 } else { Kind::P384 } && f.passes == if wide { 20 } else { 15 });
    }
}
