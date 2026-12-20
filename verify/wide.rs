// Check the locked helpers and extracted code in a temporary package.
// The low part contains nine limbs and the high part one.
use primefield::bigint::{
    Choice, I64, Limb, Uint,
    modular::{conditional_negate_in_place_wide, shr_in_place_wide, verified},
};

#[kani::proof]
fn wide_negate() {
    let words: [u64; 9] = kani::any();
    let top: u64 = kani::any();
    let flag: bool = kani::any();
    let mut lo = Uint::from_words(words);
    let mut hi = Uint::from_words([top]);
    conditional_negate_in_place_wide(&mut lo, &mut hi, Choice::from(u8::from(flag)));

    // Two's complement flips every bit and adds one. The increment
    // propagates exactly as long as the original lower words were zero.
    let mut zero = true;
    for i in 0..10 {
        let x = if i < 9 { words[i] } else { top };
        let out = if i < 9 {
            lo.to_words()[i]
        } else {
            hi.to_words()[0]
        };
        let neg = (!x).wrapping_add(u64::from(zero));
        assert_eq!(out, if flag { neg } else { x });
        zero &= x == 0;
    }
}

#[kani::proof]
fn wide_shift() {
    let words: [u64; 9] = kani::any();
    let top: u64 = kani::any();
    let mut lo = Uint::from_words(words);
    let mut hi = Uint::from_words([top]);
    let shift = if kani::any() { 62 } else { 26 };
    shr_in_place_wide(&mut lo, &mut hi, shift);
    for i in 0..9 {
        let next = if i < 8 { words[i + 1] } else { top };
        let pair = (u128::from(next) << 64) | u128::from(words[i]);
        assert_eq!(lo.to_words()[i], (pair >> shift) as u64);
    }
    assert_eq!(hi.to_words()[0], top >> shift);
}

type U = Uint<9>;
type H = Uint<1>;
const BASE: u128 = 1 << 64;

// Keep the actual widening_mul dispatch and loop. At each MAC require
// the right operands in the right order, then supply an independent
// bounded product. retrieve_column checks that primitive separately.
thread_local! {
    static ROW: std::cell::Cell<([u64; 9], u64, [u128; 9], usize)> =
        const { std::cell::Cell::new(([0; 9], 0, [0; 9], 0)) };
}

#[allow(dead_code, reason = "Called by Kani in place of carrying_mul_add")]
fn mac(x: Limb, y: Limb, a: Limb, b: Limb) -> (Limb, Limb) {
    let (words, scalar, products, i) = ROW.get();
    assert_eq!(x.0, words[i]);
    assert_eq!(y.0, scalar);
    ROW.set((words, scalar, products, i + 1));
    let t = products[i] + u128::from(a.0) + u128::from(b.0);
    (Limb(t as u64), Limb((t >> 64) as u64))
}

#[kani::proof]
#[kani::stub(Limb::carrying_mul_add, mac)]
fn widening_product() {
    let x: [u64; 9] = kani::any();
    let c: u64 = kani::any();
    let products: [u128; 9] = kani::any();
    for p in products {
        kani::assume(p <= (BASE - 1) * (BASE - 1));
    }
    ROW.set((x, c, products, 0));
    let (lo, hi) = U::from_words(x).widening_mul(&H::from_words([c]));
    assert_eq!(ROW.get().3, 9);
    let mut carry = 0;
    for i in 0..9 {
        let t = products[i] + carry;
        assert_eq!(lo.to_words()[i], t as u64);
        carry = t >> 64;
    }
    assert_eq!(u128::from(hi.to_words()[0]), carry);
}

// The backend passes a mask between the low and high Uint values.
// Compare to a single base-2^64 subtraction with a 0/1 incoming borrow.
fn subtract<const N: usize>(a: [u64; N], b: [u64; N]) -> ([u64; N], bool) {
    let mut out = [0; N];
    let mut borrow = false;
    for i in 0..N {
        let t = BASE + u128::from(a[i]) - u128::from(b[i]) - u128::from(borrow);
        out[i] = t as u64;
        borrow = t < BASE;
    }
    (out, borrow)
}

fn halves(x: [u64; 10]) -> (U, H) {
    (
        U::from_words(x[..9].try_into().unwrap()),
        H::from_words([x[9]]),
    )
}

#[kani::proof]
fn wide_borrow() {
    let a = kani::any();
    let b = kani::any();
    let (x, x_hi) = halves(a);
    let (y, y_hi) = halves(b);
    let (lo, mask) = x.borrowing_sub(&y, Limb::ZERO);
    let (hi, mask) = x_hi.borrowing_sub(&y_hi, mask);
    let (out, borrow) = subtract(a, b);
    check_words(lo, hi, out);
    assert_eq!(mask.0, if borrow { u64::MAX } else { 0 });
    kani::cover!(borrow);
    kani::cover!(!borrow);
}

fn check_words(lo: U, hi: H, out: [u64; 10]) {
    for i in 0..9 {
        assert_eq!(lo.to_words()[i], out[i]);
    }
    assert_eq!(hi.to_words()[0], out[9]);
}

fn bit(b: bool) -> Choice {
    Choice::from(u8::from(b))
}

#[kani::proof]
fn coefficient() {
    let c: i64 = kani::any();
    let neg: bool = kani::any();
    let (m, s) = I64::from_i64(c).abs_sign();
    assert_eq!(m.to_words()[0], c.unsigned_abs());
    assert_eq!(bit(neg).xor(s).to_bool(), neg != (c < 0));
}

#[kani::proof]
fn correction_factor() {
    let x: [u64; 9] = kani::any();
    let mi: u64 = kani::any();
    let k = if kani::any() { 62 } else { 26 };
    let result = verified::factor(U::from_words(x), H::from_words([mi]), k);
    let t = u128::from(x[0]) * u128::from(mi);
    assert_eq!(result.to_words()[0], (t % (1u128 << k)) as u64);
}

#[kani::proof]
fn final_subtraction() {
    let x = kani::any();
    let m = kani::any();
    let high = u64::from(kani::any::<bool>());
    let (out, carry) = verified::reduce(U::from_words(x), Limb(high), U::from_words(m));
    let (diff, borrow) = subtract(x, m);
    let keep = borrow && high == 0;
    for i in 0..9 {
        assert_eq!(out.to_words()[i], if keep { x[i] } else { diff[i] });
    }
    assert_eq!(carry.0, if borrow { 0 } else { high });
    kani::cover!(keep);
    kani::cover!(!keep && high == 0);
    kani::cover!(borrow && high == 1);
}

#[kani::proof]
fn normalization() {
    let x = kani::any();
    let m = kani::any();
    let (diff, borrow) = subtract(m, x);
    kani::assume(!borrow);
    let (s, f): (bool, bool) = kani::any();
    let out = verified::normalize(U::from_words(x), bit(s), bit(f), U::from_words(m));
    let flip = (s != f) && x.iter().any(|&word| word != 0);
    for i in 0..9 {
        assert_eq!(out.to_words()[i], if flip { diff[i] } else { x[i] });
    }
    kani::cover!(s != f && !flip);
}

// Compare the sign and magnitude separately, including cancellation
// to a signed zero. Each actual product has the top bit clear.
#[kani::proof]
fn linear_combination() {
    let (x, y): ([u64; 10], [u64; 10]) = kani::any();
    kani::assume(x[9] >> 63 == 0 && y[9] >> 63 == 0);
    let (sx, sy): (bool, bool) = kani::any();
    let (lo, hi, sign) = verified::combine(halves(x), bit(sx), halves(y), bit(sy));
    if sx == sy {
        let mut sum = [0; 10];
        let mut carry = 0;
        for i in 0..10 {
            let t = u128::from(x[i]) + u128::from(y[i]) + carry;
            sum[i] = t as u64;
            carry = t >> 64;
        }
        assert_eq!(carry, 0);
        check_words(lo, hi, sum);
        assert_eq!(sign.to_bool(), sx);
    } else {
        let (diff, borrow) = subtract(x, y);
        let out = if borrow { subtract(y, x).0 } else { diff };
        check_words(lo, hi, out);
        assert_eq!(sign.to_bool(), if borrow { sy } else { sx });
        kani::cover!(borrow);
        kani::cover!(sx && out.iter().all(|&v| v == 0));
    }
}

#[kani::proof]
fn correction_difference() {
    let (x, y, sx) = kani::any();
    let (lo, hi, sign) = verified::difference(halves(x), bit(sx), halves(y));
    let (diff, borrow) = subtract(x, y);
    check_words(lo, hi, if borrow { subtract(y, x).0 } else { diff });
    assert_eq!(sign.to_bool(), sx != borrow);
}
