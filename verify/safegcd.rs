// Compile the private helpers verbatim from the locked crate. The source
// fingerprint in check-scalars.sh forces review when the algorithm changes.
use primefield::bigint::{Choice, Uint};
include!(env!(
    "P521_SAFEGCD",
    "run scripts/check-scalars.sh to locate the locked backend"
));

#[kani::proof]
fn schedule() {
    let steps = iterations(Uint::<9>::BITS);
    assert_eq!(GCD_BATCH_SIZE, 62);
    assert_eq!(steps / GCD_BATCH_SIZE, 21);
    assert_eq!(steps % GCD_BATCH_SIZE, 26);
}

// Starting at the identity, each step at most doubles the entry bound.
// The input to the last step therefore fits in [-2^61, 2^61].
#[kani::proof]
fn signed_step() {
    let (f, g, delta): (i64, i64, i64) = kani::any();
    kani::assume(f & 1 == 1);
    let limit = 1 + 2 * i64::from(iterations(Uint::<9>::BITS));
    kani::assume(-limit <= delta && delta <= limit);
    let t: Matrix = kani::any();
    for row in t {
        for entry in row {
            kani::assume(-(1 << 61) <= entry && entry <= 1 << 61);
        }
    }

    let (next_f, next_g, next_delta, next) = jump_step(f, g, delta, t);
    let odd = g & 1 != 0;
    let swap = delta > 0 && odd;
    assert_eq!(next_f, if swap { g } else { f });
    assert_eq!(next_delta, if swap { 2 - delta } else { 2 + delta });
    // Wrapping before the arithmetic shift may change the high bit.
    // All lower 63 bits must agree with the exact signed division.
    let f = i128::from(f);
    let g = i128::from(g);
    let numerator = if swap {
        g - f
    } else if odd {
        g + f
    } else {
        g
    };
    assert_eq!(next_g & i64::MAX, (numerator / 2) as i64 & i64::MAX);
    for j in 0..2 {
        let (a, b) = (t[0][j], t[1][j]);
        let column = if swap {
            (2 * b, b - a)
        } else if odd {
            (2 * a, b + a)
        } else {
            (2 * a, b)
        };
        assert_eq!(next[0][j], column.0);
        assert_eq!(next[1][j], column.1);
    }
    kani::cover!(swap);
    kani::cover!(odd && !swap);
    kani::cover!(!odd);
}
