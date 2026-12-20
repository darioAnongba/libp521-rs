// Run against the original private helper bodies in a temporary copy.
// The low half contains nine limbs, the high half one.
use primefield::bigint::{
    Choice, Uint,
    modular::{conditional_negate_in_place_wide, shr_in_place_wide},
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
