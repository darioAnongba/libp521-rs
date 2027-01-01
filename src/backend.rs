//! Curve context, `no_std` / `std` state management, and the boundary between
//! secret and public operations.

use crate::fastp::{
    self, CURVE_WORDS, Claim, Cpu, EXTRA_WORDS, Extra, KEY_WORDS, Key, P521, ROOM_WORDS,
    SCHNORR_WORDS, Schnorr, Secret,
};
use crate::scalar_bytes;
use crate::{Error, Result};
use core::ops::{Deref, DerefMut};

#[cfg(feature = "std")]
use alloc::boxed::Box;
#[cfg(feature = "std")]
use std::cell::RefCell;
#[cfg(feature = "std")]
use std::sync::OnceLock;

/// Number of `u64` words required to initialize a [`BaseContext`] (`~320 KiB`).
pub const BASE_WORDS: usize = CURVE_WORDS;

/// Number of `u64` words required to extend a [`BaseContext`] into a [`Context`] (`~73 KiB`).
pub const EXTEND_WORDS: usize = EXTRA_WORDS + SCHNORR_WORDS;

/// Number of `u64` words required for a caller-owned prepared verification key (`~220 KiB`).
pub const VERIFIER_WORDS: usize = KEY_WORDS;

/// Number of `u64` words required as scratch room for [`Context::verify_batch`] (`~264 KiB`).
pub const BATCH_ROOM_WORDS: usize = ROOM_WORDS;

pub(crate) type Point = fastp::Point<66>;

/// Scratch workspace for curve operations (`~70 KiB`).
///
/// Construct once per thread (or keep in a `Box` / `static` in `no_std`) and
/// pass to [`Context`] methods. Under the `std` feature, top-level APIs manage
/// thread-local workspaces automatically.
pub struct Work(pub(crate) fastp::Work);

impl Work {
    /// Create a zero-initialized workspace.
    #[inline]
    pub const fn new() -> Self {
        Self(fastp::Work::new())
    }
}

impl Default for Work {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// First stage of `no_std` context initialization holding precomputed generator tables.
pub struct BaseContext<'a> {
    curve: P521<'a>,
}

impl<'a> BaseContext<'a> {
    /// Initialize the secp521r1 generator tables into `words` (at least [`BASE_WORDS`]).
    pub fn new(words: &'a mut [u64], work: &mut Work) -> Result<Self> {
        let curve = P521::new(words, &mut work.0, Cpu::detect()).map_err(|_| Error::Point)?;
        Ok(Self { curve })
    }

    /// Compile the extended and Schnorr verification programs into `words`
    /// (at least [`EXTEND_WORDS`]) and return a ready-to-use [`Context`].
    pub fn extend(&'a self, words: &'a mut [u64], work: &mut Work) -> Result<Context<'a>> {
        if words.len() < EXTEND_WORDS {
            return Err(Error::Point);
        }
        let (extra_words, schnorr_words) = words.split_at_mut(EXTRA_WORDS);
        let extra = self
            .curve
            .extend(extra_words, &mut work.0)
            .map_err(|_| Error::Point)?;
        let schnorr = self
            .curve
            .schnorr(schnorr_words, &mut work.0)
            .map_err(|_| Error::Point)?;
        Ok(Context {
            curve: &self.curve,
            extra,
            schnorr,
        })
    }
}

/// Precomputed secp521r1 curve context holding generator tables and compiled
/// verification programs.
///
/// Safe to share across threads (`Sync`). Under the default `std` feature,
/// top-level methods on [`crate::SecretKey`], [`crate::PublicKey`],
/// [`crate::Verifier`], and [`crate::batch`] manage a process-wide context and
/// thread-local [`Work`] automatically.
pub struct Context<'a> {
    pub(crate) curve: &'a P521<'a>,
    pub(crate) extra: Extra<'a, 66>,
    pub(crate) schnorr: Schnorr<'a>,
}

#[cfg(feature = "std")]
static GLOBAL_CONTEXT: OnceLock<Context<'static>> = OnceLock::new();

#[cfg(feature = "std")]
std::thread_local! {
    static THREAD_WORK: RefCell<Box<Work>> = RefCell::new(Box::new(Work::new()));
    static THREAD_BATCH_ROOM: RefCell<Option<Box<[u64; ROOM_WORDS]>>> = const { RefCell::new(None) };
}

#[cfg(feature = "std")]
pub(crate) fn with_global<T>(f: impl FnOnce(&Context<'static>, &mut Work) -> T) -> T {
    THREAD_WORK.with_borrow_mut(|w| {
        let ctx = GLOBAL_CONTEXT.get_or_init(|| {
            let base = Box::leak(Box::new(
                BaseContext::new(alloc::vec![0u64; BASE_WORDS].leak(), w)
                    .expect("pinned secp521r1 base context layout"),
            ));
            base.extend(alloc::vec![0u64; EXTEND_WORDS].leak(), w)
                .expect("pinned secp521r1 extended context layout")
        });
        f(ctx, w)
    })
}

#[cfg(feature = "std")]
pub(crate) fn with_global_batch<T>(
    f: impl FnOnce(&Context<'static>, &mut Work, &mut [u64]) -> T,
) -> T {
    with_global(|ctx, w| {
        THREAD_BATCH_ROOM.with_borrow_mut(|slot| {
            let room = slot.get_or_insert_with(|| {
                alloc::vec![0u64; ROOM_WORDS]
                    .into_boxed_slice()
                    .try_into()
                    .unwrap()
            });
            f(ctx, w, &mut room[..])
        })
    })
}

/// Sensitive bytes that are volatile-wiped on drop.
///
/// Moves and copies may leave stack traces; protect each copy and the original
/// import buffer independently.
pub struct SecretBytes<const N: usize>(pub(crate) Secret<N>);

impl<const N: usize> SecretBytes<N> {
    pub(crate) fn new(bytes: [u8; N]) -> Self {
        Self(Secret(bytes))
    }

    pub(crate) fn zero() -> Self {
        Self(Secret::zero())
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

#[inline]
pub(crate) fn accepted(valid: bool) -> bool {
    #[cfg(secp521r1_ct)]
    let valid = ct_probe::public(valid);
    valid
}

/// Canonical residue modulo `n` (`0 <= x < n`).
/// Persistent secrets are stored in [`SecretBytes`], never in this `Copy` type.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub(crate) struct Scalar(pub(crate) [u8; 66]);

impl Scalar {
    #[cfg(any(feature = "musig2", all(test, feature = "adaptor", feature = "std")))]
    pub const ZERO: Self = Self([0; 66]);
    #[cfg(feature = "musig2")]
    pub const ONE: Self = {
        let mut v = [0; 66];
        v[65] = 1;
        Self(v)
    };

    pub fn to_bytes(self) -> [u8; 66] {
        self.0
    }

    pub fn parse(x: &[u8; 66]) -> Result<Self> {
        accepted(scalar_bytes::canonical_scalar(x))
            .then_some(Self(*x))
            .ok_or(Error::Scalar)
    }

    pub fn secret(x: &[u8; 66]) -> Result<SecretBytes<66>> {
        if !accepted(scalar_bytes::valid_secret(x)) {
            return Err(Error::Scalar);
        }
        Ok(SecretBytes::new(*x))
    }

    pub fn from_secret(x: &SecretBytes<66>) -> Self {
        Self(**x)
    }

    pub fn from_be32(x: &[u8; 32]) -> Self {
        let mut out = [0u8; 66];
        out[34..].copy_from_slice(x);
        Self(out)
    }

    #[cfg(any(feature = "musig2", feature = "hd"))]
    pub fn reduce_secret(x: &mut SecretBytes<66>) -> Self {
        scalar_bytes::reduce_secret(x);
        Self(**x)
    }

    pub fn sum_in(self, ctx: &Context<'_>, other: Self, factor: Option<&Self>) -> Self {
        let mut out = Secret::zero();
        ctx.extra.scalar_sum(
            &mut out,
            &Secret(self.0),
            &Secret(other.0),
            factor.map(|s| &s.0),
        );
        Self(out.0)
    }

    #[cfg(any(feature = "adaptor", all(test, feature = "musig2", feature = "std")))]
    pub fn sub_in(self, ctx: &Context<'_>, other: Self) -> Self {
        let mut minus_one = scalar_bytes::ORDER;
        minus_one[65] -= 1;
        self.sum_in(ctx, other, Some(&Self(minus_one)))
    }

    #[cfg(any(feature = "musig2", all(test, feature = "adaptor", feature = "std")))]
    pub fn mul_in(self, ctx: &Context<'_>, other: Self) -> Self {
        Self::ZERO.sum_in(ctx, other, Some(&self))
    }
}

/// Negate a validated affine point (`(x, p - y)`). Pure byte arithmetic, works in `no_std`.
pub(crate) fn negate_point(p: Point) -> Point {
    // Since y is nonzero on prime-order secp521r1 and p = 2^521 - 1,
    // p - y = (!y) with top 7 bits masked to 0x01!
    let mut neg_y = p.0[1];
    neg_y[0] = (neg_y[0] ^ 0x01) & 0x01;
    for b in &mut neg_y[1..] {
        *b = !*b;
    }
    fastp::Point([p.0[0], neg_y])
}

impl Context<'_> {
    pub(crate) fn decompress_one(&self, _work: &mut Work, sec1: &[u8; 67]) -> Result<Point> {
        self.extra.decompress_one(sec1).map_err(|_| Error::Point)
    }

    pub(crate) fn decompress_many(
        &self,
        work: &mut Work,
        points: &mut [Point],
        sec1_bytes: &[u8],
    ) -> Result<()> {
        self.extra
            .decompress(&mut work.0, points, sec1_bytes)
            .map_err(|_| Error::Point)
    }

    /// Release only a public key or commitment. Responses stay secret through `equation_in`.
    pub(crate) fn generator_mul(&self, work: &mut Work, k: &SecretBytes<66>) -> Result<Point> {
        let p = self
            .extra
            .secret_point(&mut work.0, &k.0)
            .map_err(|_| Error::Point)?;
        #[cfg(secp521r1_ct)]
        let p = ct_probe::public(p);
        Ok(p)
    }

    /// Secret-safe equation check `s*G == rhs` used for signing self-checks and
    /// pre-signature / MuSig2 share checks.
    pub(crate) fn equation(&self, work: &mut Work, s: Scalar, rhs: Option<Point>) -> Result<()> {
        let ok = match rhs {
            None => s.0.iter().fold(0u8, |v, &b| v | b) == 0,
            Some(expected) => {
                let actual = self
                    .extra
                    .secret_point(&mut work.0, &Secret(s.0))
                    .map_err(|_| Error::Verification)?;
                actual
                    .as_ref()
                    .iter()
                    .zip(expected.as_ref())
                    .fold(0u8, |v, (&a, &b)| v | (a ^ b))
                    == 0
            }
        };
        accepted(ok).then_some(()).ok_or(Error::Verification)
    }

    pub(crate) fn verify_short(
        &self,
        work: &mut Work,
        key: &Point,
        x_r: &[u8; 66],
        y_r_odd: bool,
        s: &[u8; 66],
        e32: &[u8; 32],
    ) -> Result<()> {
        self.schnorr
            .verify_short(&self.extra, &mut work.0, key, x_r, y_r_odd, s, e32)
            .map_err(|_| Error::Verification)
    }

    pub(crate) fn verify_prepared_short(
        &self,
        work: &mut Work,
        key: &Key<66, impl AsRef<[u64]>>,
        x_r: &[u8; 66],
        y_r_odd: bool,
        s: &[u8; 66],
        e32: &[u8; 32],
    ) -> Result<()> {
        self.schnorr
            .verify_prepared_short(&self.extra, &mut work.0, key, x_r, y_r_odd, s, e32)
            .map_err(|_| Error::Verification)
    }

    pub(crate) fn rhs_short(
        &self,
        work: &mut Work,
        key: &Point,
        r: &Point,
        e32: &[u8; 32],
    ) -> Result<Option<Point>> {
        #[cfg(secp521r1_ct)]
        let e32 = &ct_probe::public(*e32);
        self.schnorr
            .rhs_short(&self.extra, &mut work.0, key, r, e32)
            .map_err(|_| Error::Point)
    }

    #[cfg(feature = "alloc")]
    pub(crate) fn rhs_prepared_short(
        &self,
        work: &mut Work,
        key: &Key<66, impl AsRef<[u64]>>,
        r: &Point,
        e32: &[u8; 32],
    ) -> Result<Option<Point>> {
        #[cfg(secp521r1_ct)]
        let e32 = &ct_probe::public(*e32);
        self.schnorr
            .rhs_prepared_short(&self.extra, &mut work.0, key, r, e32)
            .map_err(|_| Error::Point)
    }

    pub(crate) fn prepare_key<T: AsMut<[u64]>>(
        &self,
        work: &mut Work,
        words: T,
        point: &Point,
    ) -> Result<Key<66, T>> {
        self.curve
            .prepare_key(&mut work.0, words, point)
            .map_err(|_| Error::Point)
    }

    pub(crate) fn check_claims(
        &self,
        work: &mut Work,
        room: &mut [u64],
        claims: &[Claim<66>],
        random: &[[u8; 16]],
    ) -> Result<()> {
        self.schnorr
            .check_claims_short(&self.extra, &mut work.0, room, claims, random)
            .map_err(|_| Error::Verification)
    }

    pub(crate) fn tweak_point(&self, work: &mut Work, p: Point, t: Scalar) -> Result<Point> {
        self.extra
            .add_public_tweak(&mut work.0, &p, &t.0)
            .map_err(|_| Error::Point)
    }

    #[cfg(any(feature = "adaptor", feature = "musig2", feature = "hd"))]
    pub(crate) fn add_points(
        &self,
        work: &mut Work,
        lhs: Option<Point>,
        rhs: Point,
    ) -> Result<Option<Point>> {
        match lhs {
            None => Ok(Some(rhs)),
            Some(p) => self
                .extra
                .public_add(&mut work.0, &p, &rhs)
                .map_err(|_| Error::Point),
        }
    }

    #[cfg(feature = "musig2")]
    pub(crate) fn linear_point(
        &self,
        work: &mut Work,
        r: Option<Point>,
        p: Point,
        e: Scalar,
    ) -> Result<Option<Point>> {
        match r {
            None => self.extra.public_multiple(&mut work.0, &p, &e.0),
            Some(r) => self.extra.public_rhs(&mut work.0, &p, &r, &e.0),
        }
        .map_err(|_| Error::Point)
    }

    #[cfg(feature = "hd")]
    pub(crate) fn public_child(&self, work: &mut Work, parent: Point, t: Scalar) -> Result<Point> {
        if accepted(t.0.iter().fold(0u8, |v, &b| v | b) == 0) {
            return Ok(parent);
        }
        let offset = self.generator_mul(work, &SecretBytes::new(t.0))?;
        self.add_points(work, Some(parent), offset)?
            .ok_or(Error::Point)
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::PublicKey;
    use alloc::vec;
    use alloc::vec::Vec;
    use p521::{
        ProjectivePoint, Scalar as RcScalar,
        elliptic_curve::{
            PrimeField,
            sec1::{FromSec1Point, ToSec1Point},
        },
    };

    fn rc_scalar_from_66(b: &[u8; 66]) -> RcScalar {
        RcScalar::from_repr((*b).into()).expect("canonical scalar")
    }

    fn rc_scalar_to_66(s: RcScalar) -> [u8; 66] {
        s.to_repr().into()
    }

    fn rc_point_to_fastp(p: ProjectivePoint) -> Point {
        let ep = p.to_affine().to_sec1_point(false);
        let x: [u8; 66] = ep.x().unwrap().as_slice().try_into().unwrap();
        let y: [u8; 66] = ep.y().unwrap().as_slice().try_into().unwrap();
        fastp::Point([x, y])
    }

    fn fastp_to_rc_point(p: Point) -> ProjectivePoint {
        let mut unc = [0u8; 133];
        unc[0] = 0x04;
        unc[1..67].copy_from_slice(&p.0[0]);
        unc[67..133].copy_from_slice(&p.0[1]);
        let ep = p521::Sec1Point::from_bytes(unc).unwrap();
        ProjectivePoint::from_sec1_point(&ep).unwrap()
    }

    fn make_claim(d: RcScalar, k: RcScalar, e32: [u8; 32]) -> (Claim<66>, bool) {
        let mut e66 = [0u8; 66];
        e66[34..].copy_from_slice(&e32);
        let e = rc_scalar_from_66(&e66);
        let p = ProjectivePoint::GENERATOR * d;
        let r = ProjectivePoint::GENERATOR * k;
        let s = k + e * d;
        let r_pt = rc_point_to_fastp(r);
        let y_odd = (r_pt.0[1][65] & 1) == 1;
        (
            Claim {
                key: rc_point_to_fastp(p),
                r: r_pt,
                s: rc_scalar_to_66(s),
                h: e66,
            },
            y_odd,
        )
    }

    #[test]
    fn bridge_algebraic_edge_cases_match_reference() {
        let d = RcScalar::from(17u64);
        let p_rc = ProjectivePoint::GENERATOR * d;
        let p_fp = rc_point_to_fastp(p_rc);

        with_global_batch(|ctx, work, room| {
            let prep = ctx.prepare_verifier(work, PublicKey(p_fp));

            // 1. Valid s == 0 (R = -e*P, so R + e*P = O = 0*G) for both odd and even e32.
            for e32 in [
                {
                    let mut e = [0u8; 32];
                    e[31] = 1;
                    e
                },
                {
                    let mut e = [0u8; 32];
                    e[31] = 2;
                    e
                },
                [0xff; 32],
                {
                    let mut e = [0xff; 32];
                    e[31] = 0xfe;
                    e
                },
            ] {
                let mut e66 = [0u8; 66];
                e66[34..].copy_from_slice(&e32);
                let e = rc_scalar_from_66(&e66);
                let k = -(e * d); // makes s = k + e*d == 0!
                let (claim, y_odd) = make_claim(d, k, e32);
                assert_eq!(claim.s, [0u8; 66]);

                ctx.verify_short(work, &p_fp, &claim.r.0[0], y_odd, &claim.s, &e32)
                    .expect("verify_short must accept valid s == 0");
                ctx.verify_prepared_short(work, &prep.table, &claim.r.0[0], y_odd, &claim.s, &e32)
                    .expect("verify_prepared_short must accept valid s == 0");
                assert!(
                    ctx.verify_short(work, &p_fp, &claim.r.0[0], !y_odd, &claim.s, &e32)
                        .is_err()
                );
                assert!(
                    ctx.verify_prepared_short(
                        work,
                        &prep.table,
                        &claim.r.0[0],
                        !y_odd,
                        &claim.s,
                        &e32
                    )
                    .is_err()
                );
                assert!(
                    ctx.rhs_short(work, &p_fp, &claim.r, &e32)
                        .unwrap()
                        .is_none(),
                    "rhs_short must return None for R == -e*P"
                );
                assert!(
                    ctx.rhs_prepared_short(work, &prep.table, &claim.r, &e32)
                        .unwrap()
                        .is_none(),
                    "rhs_prepared_short must return None for R == -e*P"
                );
                ctx.check_claims(work, room, &[claim], &[[0x11; 16]])
                    .expect("check_claims must accept valid s == 0");
            }

            // 2. Valid e32 == 0 (R = s*G).
            {
                let e32 = [0u8; 32];
                let (claim, y_odd) = make_claim(d, RcScalar::from(99u64), e32);
                ctx.verify_short(work, &p_fp, &claim.r.0[0], y_odd, &claim.s, &e32)
                    .expect("verify_short must accept valid e == 0");
                ctx.verify_prepared_short(work, &prep.table, &claim.r.0[0], y_odd, &claim.s, &e32)
                    .expect("verify_prepared_short must accept valid e == 0");
                assert_eq!(
                    ctx.rhs_short(work, &p_fp, &claim.r, &e32).unwrap(),
                    Some(claim.r)
                );
                assert_eq!(
                    ctx.rhs_prepared_short(work, &prep.table, &claim.r, &e32)
                        .unwrap(),
                    Some(claim.r)
                );
                ctx.check_claims(work, room, &[claim], &[[0x22; 16]])
                    .expect("check_claims must accept valid e == 0");
            }

            // 3. Point doubling inside rhs_short / rhs_prepared_short (R == +e*P => R + e*P == 2*e*P).
            for last_byte in [1u8, 2, 7, 8] {
                let mut e32 = [0u8; 32];
                e32[31] = last_byte;
                let mut e66 = [0u8; 66];
                e66[34..].copy_from_slice(&e32);
                let e = rc_scalar_from_66(&e66);
                let r_rc = p_rc * e; // R == e*P triggers doubling (F == 0 in join_points)
                let r_fp = rc_point_to_fastp(r_rc);
                let expected = rc_point_to_fastp(r_rc + r_rc);
                assert_eq!(
                    ctx.rhs_short(work, &p_fp, &r_fp, &e32).unwrap(),
                    Some(expected),
                    "rhs_short doubling fallback mismatch for e={last_byte}"
                );
                assert_eq!(
                    ctx.rhs_prepared_short(work, &prep.table, &r_fp, &e32)
                        .unwrap(),
                    Some(expected),
                    "rhs_prepared_short doubling fallback mismatch for e={last_byte}"
                );
            }

            // 4. F == 0 fallback inside verify_short when e is even and s*G == +(e+1)*P (so s*G - e_odd*P == O!).
            {
                let mut e32 = [0u8; 32];
                e32[31] = 6; // even, so e_odd = 7
                let mut e66 = [0u8; 66];
                e66[34..].copy_from_slice(&e32);
                let k = d; // s = k + 6*d = 7*d = e_odd*d -> s*G - e_odd*P == O!
                let (claim, y_odd) = make_claim(d, k, e32);
                ctx.verify_short(work, &p_fp, &claim.r.0[0], y_odd, &claim.s, &e32)
                    .expect("verify_short must fall back cleanly when s*G == e_odd*P");
                ctx.verify_prepared_short(work, &prep.table, &claim.r.0[0], y_odd, &claim.s, &e32)
                    .expect("verify_prepared_short must accept");
                assert!(
                    ctx.verify_short(work, &p_fp, &claim.r.0[0], !y_odd, &claim.s, &e32)
                        .is_err()
                );
            }

            // 5. Differential rhs_short & rhs_prepared_short across odd/even/boundary e32.
            for (idx, e32) in [
                [0x00; 32],
                [0xff; 32],
                [0xaa; 32],
                [0x55; 32],
                {
                    let mut e = [0u8; 32];
                    e[0] = 0x80;
                    e
                },
                {
                    let mut e = [0u8; 32];
                    e[0] = 0x80;
                    e[31] = 1;
                    e
                },
            ]
            .into_iter()
            .enumerate()
            {
                let r_rc = ProjectivePoint::GENERATOR * RcScalar::from((idx as u64) + 101);
                let r_fp = rc_point_to_fastp(r_rc);
                let mut e66 = [0u8; 66];
                e66[34..].copy_from_slice(&e32);
                let e = rc_scalar_from_66(&e66);
                let expected = r_rc + p_rc * e;
                let got1 = ctx.rhs_short(work, &p_fp, &r_fp, &e32).unwrap().unwrap();
                let got2 = ctx
                    .rhs_prepared_short(work, &prep.table, &r_fp, &e32)
                    .unwrap()
                    .unwrap();
                assert_eq!(fastp_to_rc_point(got1), expected);
                assert_eq!(fastp_to_rc_point(got2), expected);
            }
        });
    }

    #[test]
    fn batch_short_group_boundaries_collisions_and_extremes() {
        with_global_batch(|ctx, work, room| {
            // Build 170 valid claims mixing distinct keys, repeated keys, e=0, and s=0.
            let mut claims = Vec::with_capacity(170);
            for i in 0u64..170 {
                let d = RcScalar::from(i + 10);
                let mut e32 = [0u8; 32];
                for (j, b) in e32.iter_mut().enumerate() {
                    *b = ((i * 29 + (j as u64) * 13 + 7) & 0xff) as u8;
                }
                let k = if i == 5 {
                    // Valid s == 0 claim inside batch.
                    let mut e66 = [0u8; 66];
                    e66[34..].copy_from_slice(&e32);
                    -(rc_scalar_from_66(&e66) * d)
                } else {
                    RcScalar::from(i * 19 + 3)
                };
                if i == 11 {
                    e32 = [0u8; 32]; // Valid e == 0 claim inside batch.
                }
                claims.push(make_claim(d, k, e32).0);
            }

            // Exercise exact group and row boundaries: 1, 2, 7, 8, 14, 15, 64, 83, 84, 166, 167.
            for &len in &[1usize, 2, 7, 8, 14, 15, 64, 83, 84, 166, 167] {
                let random_mix: Vec<[u8; 16]> = (0..len)
                    .map(|i| {
                        let mut r = [0u8; 16];
                        for (j, b) in r.iter_mut().enumerate() {
                            *b = ((i * 41 + j * 17 + 5) & 0xff) as u8;
                        }
                        r
                    })
                    .collect();
                ctx.check_claims(work, room, &claims[..len], &random_mix)
                    .unwrap_or_else(|e| panic!("batch len={len} failed: {e}"));
            }

            // Extreme randomizer bit patterns: all-zero (w=1) and all-0xff (w=2^129 - 1).
            let zeros = vec![[0x00u8; 16]; 83];
            let ones = vec![[0xffu8; 16]; 83];
            ctx.check_claims(work, room, &claims[..83], &zeros)
                .expect("all-zero randomizers failed");
            ctx.check_claims(work, room, &claims[..83], &ones)
                .expect("all-0xff randomizers failed");

            // Maximum key repetition (83 claims under one key with e = 2^256 - 1 and w = 2^129 - 1).
            let d_same = RcScalar::from(777u64);
            let same_key_claims: Vec<Claim<66>> = (0..83u64)
                .map(|i| make_claim(d_same, RcScalar::from(i + 1), [0xff; 32]).0)
                .collect();
            ctx.check_claims(work, room, &same_key_claims, &ones)
                .expect("83x repeated key at max H_j failed");

            // Duplicate identical claims (same key & same R -> triggers MET == 0 -> one_by_one fallback).
            let dup = vec![claims[0], claims[0], claims[1], claims[0]];
            ctx.check_claims(work, room, &dup, &[[3u8; 16]; 4])
                .expect("duplicate claims fallback must accept valid batch");
            let mut bad_dup = dup.clone();
            bad_dup[3].s[65] ^= 1;
            assert!(
                ctx.check_claims(work, room, &bad_dup, &[[3u8; 16]; 4])
                    .is_err(),
                "duplicate claims fallback must reject corrupted copy"
            );

            // Off-curve point injection must be rejected (OFF != 0).
            let mut off_curve = claims[..4].to_vec();
            off_curve[2].r.0[1][65] ^= 1;
            assert!(
                ctx.check_claims(work, room, &off_curve, &[[9u8; 16]; 4])
                    .is_err(),
                "off-curve R must be rejected"
            );

            // Out-of-range scalar (s == n) must be rejected.
            let mut bad_s = claims[..4].to_vec();
            bad_s[1].s = scalar_bytes::ORDER;
            assert!(
                ctx.check_claims(work, room, &bad_s, &[[9u8; 16]; 4])
                    .is_err(),
                "s == n must be rejected"
            );
        });
    }
}
