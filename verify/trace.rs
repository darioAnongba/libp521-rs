// Test-only callbacks in a temporary copy of the locked arithmetic backend.
// Inputs come exclusively from Lean. Compare final states to the unmodified
// public Scalar operations as well as every intermediate state to Lean.
use p521::{NistP521, Scalar, elliptic_curve::Curve};
use primefield::{
    MontyFieldElement, MontyFieldParams,
    bigint::{Limb, Uint, modular::*},
};
use std::io::{self, BufRead};

type U = Uint<9>;
fn params<M: MontyFieldParams<9>>(_: MontyFieldElement<M, 9>) -> FixedMontyParams<9> {
    M::PARAMS
}

fn from_raw(x: U) -> Scalar {
    Scalar::from(MontyFieldElement::from_montgomery_words(x.to_words()))
}

fn raw(x: Scalar) -> U {
    U::from_words(MontyFieldElement::from(x).to_montgomery_words())
}

fn words(v: &[Limb]) {
    for w in v {
        print!(" {}", w.0);
    }
}

fn trace(x: U, y: U) {
    let p = params(MontyFieldElement::from(Scalar::ONE));
    let n = p.modulus().as_ref();
    let inv = p.mod_neg_inv();
    let a = from_raw(x);
    for (name, rhs, expected) in [
        ("import", *p.r2(), Scalar::from_uint(&x).unwrap()),
        ("multiply", y, a * from_raw(y)),
        ("square", x, a.square()),
    ] {
        let mut out = U::ZERO;
        let carry = trace_montgomery_multiply_inner(
            x.as_limbs(),
            rhs.as_limbs(),
            out.as_mut_limbs(),
            n.as_limbs(),
            inv,
            |factor, row, high| {
                print!("{name} {factor} {high}");
                words(row);
                println!();
            },
        );
        assert_eq!(carry.0, 0);
        let reduced = out.add_mod(&U::ZERO, NistP521::ORDER.as_nz_ref());
        assert_eq!(reduced, raw(expected));
    }
    let mut out = U::ZERO;
    trace_montgomery_retrieve_inner(
        x.as_limbs(),
        out.as_mut_limbs(),
        n.as_limbs(),
        inv,
        |factor, row| {
            print!("retrieve {}", factor.0);
            words(row);
            println!();
        },
    );
    assert_eq!(out, a.to_canonical());

    let result = trace_invert_odd_mod_precomp::<9, false>(
        &x,
        p.modulus(),
        p.mod_inv().to_words()[0],
        p.r2(),
        |width, delta, t, values| {
            print!("batch {width} {delta}");
            for entry in t.into_iter().flatten() {
                print!(" {entry}");
            }
            for (negative, v) in values {
                print!(" {}", u8::from(negative && v != U::ZERO));
                words(v.as_limbs());
            }
            println!();
        },
    );
    let inverse = a.invert();
    assert_eq!(result.is_some().to_bool(), bool::from(inverse.is_some()));
    if result.is_some().to_bool() {
        let value = result.to_inner_unchecked();
        assert_eq!(value, raw(inverse.unwrap()));
        print!("inverse");
        words(value.as_limbs());
        println!();
    } else {
        assert_eq!(x, U::ZERO);
        println!("none");
    }
}

fn main() {
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        assert_eq!(fields.next(), Some("case"));
        let mut read = || {
            U::from_words(std::array::from_fn(|_| {
                fields.next().unwrap().parse().unwrap()
            }))
        };
        let (x, y) = (read(), read());
        assert!(fields.next().is_none());
        assert!(x < *NistP521::ORDER.as_ref() && y < *NistP521::ORDER.as_ref());
        println!("{line}");
        trace(x, y);
        count += 1;
    }
    assert!(count > 0);
}
