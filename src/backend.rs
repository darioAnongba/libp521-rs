//! Shared curve state and the boundary between secret and public operations.
use crate::{Error, Result};
use fastp::{CURVE_WORDS, Cpu, EXTRA_WORDS, Extra, P521, Secret, Work};
use std::cell::RefCell;
use std::ops::{Add, AddAssign, Deref, DerefMut, Mul, Neg, Sub};
use std::sync::OnceLock;

mod bytes {
    include!("../interop/fastp/src/scalar_bytes.rs");
}

type Curve = Extra<'static, 66>;
pub(crate) type Point = fastp::Point<66>;
pub(crate) type Table = [u64; Curve::SCHNORR_WORDS];

// The backing storage is allocated exactly once. fastp borrows its tables for
// as long as the process uses this curve. Work never escapes the short call.
static CURVE: OnceLock<Curve> = OnceLock::new();
thread_local! {
    static WORK: RefCell<Work> = const { RefCell::new(Work::new()) };
}
fn with_curve<T>(f: impl FnOnce(&Curve, &mut Work) -> T) -> T {
    WORK.with_borrow_mut(|w| {
        let c = CURVE.get_or_init(|| {
            let base = P521::new(vec![0; CURVE_WORDS].leak(), w, Cpu::detect())
                .expect("pinned P-521 curve layout");
            Box::leak(Box::new(base))
                .extend(vec![0; EXTRA_WORDS].leak(), w)
                .expect("pinned P-521 extension layout")
        });
        f(c, w)
    })
}

/// Sensitive bytes that fastp wipes on drop. Moves and copies may leave
/// traces. Protect each copy and the original import buffer independently.
pub struct SecretBytes<const N: usize>(Secret<N>);
impl<const N: usize> SecretBytes<N> {
    pub(crate) fn new(bytes: [u8; N]) -> Self {
        Self(Secret(bytes))
    }
}
impl<const N: usize> Clone for SecretBytes<N> {
    fn clone(&self) -> Self {
        Self::new(**self)
    }
}
impl<const N: usize> Deref for SecretBytes<N> {
    type Target = [u8; N];
    fn deref(&self) -> &Self::Target {
        &self.0.0
    }
}
impl<const N: usize> DerefMut for SecretBytes<N> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0.0
    }
}
impl<const N: usize> AsRef<[u8]> for SecretBytes<N> {
    fn as_ref(&self) -> &[u8] {
        &self[..]
    }
}

fn accepted(valid: bool) -> bool {
    #[cfg(p521_ct)]
    let valid = ct_probe::public(valid);
    valid
}

// Always a canonical residue. Comparisons with PartialEq are public only.
// Persistent secrets are stored in SecretBytes, never in this Copy type.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub(crate) struct Scalar([u8; 66]);

impl Scalar {
    pub const ZERO: Self = Self([0; 66]);
    pub const ONE: Self = {
        let mut v = [0; 66];
        v[65] = 1;
        Self(v)
    };

    pub fn to_bytes(self) -> [u8; 66] {
        self.0
    }
    pub fn parse(x: &[u8; 66]) -> Result<Self> {
        accepted(bytes::canonical(x))
            .then_some(Self(*x))
            .ok_or(Error::Scalar)
    }

    pub fn secret(x: &[u8; 66]) -> Result<SecretBytes<66>> {
        if !accepted(bytes::valid_secret(x)) {
            return Err(Error::Scalar);
        }
        Ok(SecretBytes::new(*x))
    }

    pub fn from_secret(x: &SecretBytes<66>) -> Self {
        Self(**x)
    }

    pub fn reduce(mut x: [u8; 66]) -> Self {
        bytes::reduce_secret(&mut x);
        Self(x)
    }

    fn sum(self, other: Self, factor: Option<&Self>) -> Self {
        let mut out = Secret::zero();
        with_curve(|c, _| {
            c.scalar_sum(
                &mut out,
                &Secret(self.0),
                &Secret(other.0),
                factor.map(|s| &s.0),
            )
        });
        Self(out.0)
    }
}
impl Add for Scalar {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        self.sum(other, None)
    }
}
impl AddAssign for Scalar {
    fn add_assign(&mut self, other: Self) {
        *self = *self + other;
    }
}
impl Mul for Scalar {
    type Output = Self;
    // All protocol products put the public factor on the left.
    fn mul(self, other: Self) -> Self {
        Self::ZERO.sum(other, Some(&self))
    }
}
impl Neg for Scalar {
    type Output = Self;
    fn neg(self) -> Self {
        Self::ZERO - self
    }
}
impl Sub for Scalar {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        let mut minus_one = bytes::ORDER;
        minus_one[65] -= 1;
        self.sum(other, Some(&Self(minus_one)))
    }
}
#[cfg(test)]
impl From<u64> for Scalar {
    fn from(n: u64) -> Self {
        let mut out = [0; 66];
        out[58..].copy_from_slice(&n.to_be_bytes());
        Self(out)
    }
}

pub(crate) fn decode(sec: &[u8; 67]) -> Result<Point> {
    let mut out = [fastp::Point([[0; 66]; 2])];
    with_curve(|c, w| c.decompress(w, &mut out, sec)).map_err(|_| Error::Point)?;
    Ok(out[0])
}

// Release only a public key or commitment. Responses take the separate
// equation path below and stay secret through the comparison.
pub(crate) fn generator_mul(k: &SecretBytes<66>) -> Result<Point> {
    let p = with_curve(|c, w| c.secret_point(w, &k.0)).map_err(|_| Error::Point)?;
    #[cfg(p521_ct)]
    let p = ct_probe::public(p);
    Ok(p)
}

pub(crate) fn equation(s: Scalar, rhs: Option<Point>) -> Result<()> {
    let ok = match rhs {
        None => s.0.iter().fold(0, |v, b| v | b) == 0,
        Some(expected) => {
            let actual = with_curve(|c, w| c.secret_point(w, &Secret(s.0)))
                .map_err(|_| Error::Verification)?;
            actual
                .as_ref()
                .iter()
                .zip(expected.as_ref())
                .fold(0, |v, (a, b)| v | (a ^ b))
                == 0
        }
    };
    accepted(ok).then_some(()).ok_or(Error::Verification)
}

// A watch-only chain code can still be sensitive. Only the fixed-base
// operation sees its derived scalar. The difference between the public
// child and parent is tG, including the observable zero-offset case.
pub(crate) fn public_child(parent: Point, t: Scalar) -> Result<Point> {
    if accepted(t.0.iter().fold(0, |v, b| v | b) == 0) {
        return Ok(parent);
    }
    let offset = generator_mul(&SecretBytes::new(t.0))?;
    add(Some(parent), offset)?.ok_or(Error::Point)
}

// The following functions take only public points and public coefficients.
// None is the group identity. Backend failures must never become an identity.
pub(crate) fn prepare(key: &Point) -> Table {
    with_curve(|c, w| c.prepare_schnorr(w, key)).expect("validated public key")
}
pub(crate) fn add(lhs: Option<Point>, rhs: Point) -> Result<Option<Point>> {
    match lhs {
        None => Ok(Some(rhs)),
        Some(p) => with_curve(|c, w| c.public_add(w, &p, &rhs)).map_err(|_| Error::Point),
    }
}
pub(crate) fn linear(r: Option<Point>, p: Point, e: Scalar) -> Result<Option<Point>> {
    with_curve(|c, w| match r {
        None => c.public_multiple(w, &p, &e.0),
        Some(r) => c.public_rhs(w, &p, &r, &e.0),
    })
    .map_err(|_| Error::Point)
}
pub(crate) fn rhs(r: Point, key: Point, e: Scalar, table: Option<&Table>) -> Result<Option<Point>> {
    // fastp uses the public challenge as a variable-time coefficient.
    #[cfg(p521_ct)]
    let e = ct_probe::public(e);
    with_curve(|c, w| c.schnorr_rhs(w, &key, &r, &e.0, table)).map_err(|_| Error::Point)
}
pub(crate) fn tweak(p: Point, t: Scalar) -> Result<Point> {
    with_curve(|c, w| c.add_public_tweak(w, &p, &t.0)).map_err(|_| Error::Point)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn watch_only_zero_offset_and_cancellation() {
        let parent = generator_mul(&SecretBytes::new(Scalar::ONE.to_bytes())).unwrap();
        let same = public_child(parent, Scalar::ZERO).unwrap();
        assert_eq!(same.as_ref(), parent.as_ref());
        assert!(matches!(
            public_child(parent, -Scalar::ONE),
            Err(Error::Point)
        ));
    }
}
