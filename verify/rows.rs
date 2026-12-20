// One in-place RustCrypto row versus the low-to-high recurrence in
// Montgomery.lean. The outer induction supplies an incoming high carry of zero.
use primefield::bigint::{Limb, WideWord, Word};

const MAX_PRODUCT: u128 = (u64::MAX as u128) * (u64::MAX as u128);

#[kani::proof]
fn product_row() {
    let nlimbs = 9;
    let xy: [u128; 9] = kani::any();
    let um_products: [u128; 9] = kani::any();
    let old: [u64; 9] = kani::any();
    let mut out = old.map(Limb);
    let mut meta_carry = 0u128;
    let mod_neg_inv = Limb(kani::any());
    for i in 0..9 {
        kani::assume(xy[i] <= MAX_PRODUCT);
        kani::assume(um_products[i] <= MAX_PRODUCT);
    }
    let u = include!(concat!(env!("P521_BACKEND"), "/mul.rs"));
    let low = (xy[0] + u128::from(old[0])) as u64;
    assert_eq!(u, (u128::from(low) * u128::from(mod_neg_inv.0)) as u64);

    let mut carry = 0;
    for j in 0..9 {
        // Use a 129-bit sum instead of splitting the two products.
        let a = xy[j] + u128::from(old[j]);
        let b = um_products[j] + carry;
        let (sum, overflow) = a.overflowing_add(b);
        if j > 0 {
            assert_eq!(out[j - 1].0, sum as u64);
        }
        carry = (sum >> 64) + (u128::from(overflow) << 64);
        assert!(carry <= 2 * u128::from(u64::MAX));
    }
    assert_eq!(out[8].0, carry as u64);
    assert_eq!(meta_carry, carry >> 64);
}

// retrieve_column checks the actual Limb primitive for arbitrary operands.
// Here supply each product independently and retain both addends from Rust.
fn mac(product: u128, word: Limb, carry: Limb) -> (Limb, Limb) {
    let t = product + u128::from(word.0) + u128::from(carry.0);
    (Limb(t as u64), Limb((t >> 64) as u64))
}

#[kani::proof]
fn retrieve_row() {
    let nlimbs = 9;
    let old: [u64; 9] = kani::any();
    let products: [u128; 9] = kani::any();
    for p in products {
        kani::assume(p <= MAX_PRODUCT);
    }
    let xi = Limb(kani::any());
    let mut out = old.map(Limb);
    let mod_neg_inv = Limb(kani::any());
    let u = include!(concat!(env!("P521_BACKEND"), "/retrieve.rs"));
    let low = (u128::from(old[0]) + u128::from(xi.0)) as u64;
    assert_eq!(u.0, (u128::from(low) * u128::from(mod_neg_inv.0)) as u64);

    let mut carry = u128::from(xi.0);
    for j in 0..9 {
        let t = products[j] + u128::from(old[j]) + carry;
        if j > 0 {
            assert_eq!(out[j - 1].0, t as u64);
        }
        carry = t >> 64;
    }
    assert_eq!(u128::from(out[8].0), carry);
}
