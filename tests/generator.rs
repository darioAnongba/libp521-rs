//! Exercise the locked P-521 table against repeated additions and doublings.
//! Generator.lean models the signed selection and the spacing of these tables.
use p521::{NistP521, ProjectivePoint as Point, Scalar, elliptic_curve::Group};
use primeorder::{PrimeCurveWithBasepointTable, Radix16Decomposition, Radix16Digits};

#[test]
fn signed_entries_match_each_window() {
    let table = <NistP521 as PrimeCurveWithBasepointTable<67>>::BASEPOINT_TABLE;
    let mut base = Point::GENERATOR;
    for window in table.iter() {
        assert_eq!(window.select(0), Point::IDENTITY);
        let mut multiple = Point::IDENTITY;
        for digit in 1..=8 {
            multiple += base;
            assert_eq!(window.select(digit), multiple);
            assert_eq!(window.select(-digit), -multiple);
            assert_ne!(window.select(-digit), multiple);
        }
        for _ in 0..8 {
            base = base.double();
        }
    }
}

#[test]
fn carries_cross_byte_boundaries() {
    // 0x78 gives -8 twice and passes a carry into the following 0xff
    // digits. The run of ones propagates it into the top byte.
    let mut bytes = [0xff; 66];
    bytes[0] = 0;
    bytes[65] = 0x78;
    let scalar = Scalar::from_bytes(&bytes.into()).unwrap();
    let digits = Radix16Decomposition::<Radix16Digits<NistP521>>::new(&scalar);
    assert_eq!((digits[0], digits[1]), (-8, -8));
    for i in 2..130 {
        assert_eq!(digits[i], 0);
    }
    assert_eq!((digits[130], digits[131], digits[132]), (1, 0, 0));

    // Set bit 520 and keep the scalar below the order. The penultimate
    // byte passes another carry into the top digit without overflowing it.
    bytes[0] = 1;
    bytes[1] = 0x80;
    let scalar = Scalar::from_bytes(&bytes.into()).unwrap();
    let digits = Radix16Decomposition::<Radix16Digits<NistP521>>::new(&scalar);
    assert_eq!((digits[128], digits[129]), (1, -8));
    assert_eq!((digits[130], digits[131], digits[132]), (2, 0, 0));
}
