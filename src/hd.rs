//! Experimental hierarchical deterministic (HD) key derivation over secp521r1.
//!
//! This module is opt-in (`feature = "hd"`, requires `tiny-keccak`) and is
//! **not** standardized by `bip-schnorr-secp521r1`. Derivation uses `libp521/v6`
//! framed SHAKE256 with masked 521-bit scalar draws (`hd/master`, `hd/hardened`,
//! `hd/normal`, `hd/id`) and legacy packed public-point inputs (`bit 7 = y_0`,
//! `bit 0 = x_520`) for cross-implementation compatibility with Go `Roasbeef/libp521`.
//!
//! Derived [`Extended<SecretKey>`] and [`Extended<PublicKey>`] values hold
//! standard crate [`SecretKey`] and [`PublicKey`] types whose wire encodings
//! follow `bip-schnorr-secp521r1` (`0x10`/`0x14` and `0x08..=0x0B`).

#[cfg(feature = "std")]
use crate::backend;
use crate::backend::{Context, Scalar, SecretBytes, Work};
use crate::hash::framed_shake256;
use crate::wire::hd_wire::{Envelope, Origin, encode_v6_packed, v6_packed_to_sec1};
use crate::{Error, PublicKey, Result, SecretKey};

/// First hardened child index (`2^31`).
pub const HARDENED: u32 = 1 << 31;

/// A key paired with its 64-byte chain code.
///
/// A parent public node combined with any non-hardened child secret key reveals
/// the parent secret key.
pub struct Extended<K> {
    /// Key at this derivation node.
    pub key: K,
    /// 64-byte chain code used for child derivation.
    pub chain: [u8; 64],
}

fn split(tag: &str, parts: &[&[u8]]) -> (Scalar, [u8; 64]) {
    let block = SecretBytes::new(framed_shake256::expand::<130>(tag, parts));
    (
        framed_shake256::reduce_masked(block[..66].try_into().unwrap()),
        block[66..].try_into().unwrap(),
    )
}

fn v6_point_bytes(pk: PublicKey) -> [u8; 66] {
    let p = pk.point();
    encode_v6_packed(&p.0[0], &p.0[1])
}

impl Extended<SecretKey> {
    /// Derive a root extended secret key from 32..=64 seed bytes.
    pub fn master(seed: &[u8]) -> Result<Self> {
        if !(32..=64).contains(&seed.len()) {
            return Err(Error::Seed);
        }
        let (d, chain) = split("hd/master", &[seed]);
        Ok(Self {
            key: SecretKey::from_scalar_bytes(&d.to_bytes())?,
            chain,
        })
    }

    /// Drop private material while preserving the chain code.
    #[cfg(feature = "std")]
    pub fn neuter(&self) -> Extended<PublicKey> {
        Extended {
            key: self.key.public_key(),
            chain: self.chain,
        }
    }

    /// Drop private material in a caller-owned context.
    pub fn neuter_in(&self, ctx: &Context<'_>, work: &mut Work) -> Extended<PublicKey> {
        Extended {
            key: ctx.public_key(work, &self.key),
            chain: self.chain,
        }
    }

    /// Derive a normal or hardened child key.
    #[cfg(feature = "std")]
    pub fn child(&self, index: u32) -> Result<Self> {
        let public = if index < HARDENED {
            Some(self.neuter())
        } else {
            None
        };
        backend::with_global(|ctx, _| self.derive_with_parent(ctx, index, public.as_ref()))
    }

    /// Derive a normal or hardened child key in a caller-owned context.
    pub fn child_in(&self, ctx: &Context<'_>, work: &mut Work, index: u32) -> Result<Self> {
        let public = if index < HARDENED {
            Some(self.neuter_in(ctx, work))
        } else {
            None
        };
        self.derive_with_parent(ctx, index, public.as_ref())
    }

    fn derive_with_parent(
        &self,
        ctx: &Context<'_>,
        index: u32,
        parent: Option<&Extended<PublicKey>>,
    ) -> Result<Self> {
        let (t, chain) = if index >= HARDENED {
            split(
                "hd/hardened",
                &[
                    &self.chain,
                    &*self.key.to_scalar_bytes(),
                    &index.to_be_bytes(),
                ],
            )
        } else {
            parent
                .expect("normal derivation requires parent pubkey")
                .normal(index)
        };
        let next = self.key.scalar().sum_in(ctx, t, None);
        Ok(Self {
            key: SecretKey::from_scalar_bytes(&next.to_bytes())?,
            chain,
        })
    }
}

impl Extended<PublicKey> {
    fn normal(&self, index: u32) -> (Scalar, [u8; 64]) {
        let packed = v6_point_bytes(self.key);
        split("hd/normal", &[&self.chain, &packed, &index.to_be_bytes()])
    }

    /// Derive a normal child without private material.
    #[cfg(feature = "std")]
    pub fn child(&self, index: u32) -> Result<Self> {
        backend::with_global(|ctx, work| self.child_in(ctx, work, index))
    }

    /// Derive a normal child in a caller-owned context.
    pub fn child_in(&self, ctx: &Context<'_>, work: &mut Work, index: u32) -> Result<Self> {
        if index >= HARDENED {
            return Err(Error::Hardened);
        }
        let (t, chain) = self.normal(index);
        let point = ctx.public_child(work, self.key.point(), t)?;
        Ok(Self {
            key: PublicKey::from_point(point),
            chain,
        })
    }
}

/// 32-byte identifier for an HD public key (parent fingerprint is the first 4 bytes).
///
/// Neither field authenticates ancestry or commits to the chain code.
pub fn identifier(key: PublicKey) -> [u8; 32] {
    let packed = v6_point_bytes(key);
    framed_shake256::expand("hd/id", &[&packed])
}

/// An extended key paired with serializable ancestry metadata (146-byte envelope).
///
/// The provisional 146-byte envelope (`"P521" || 6 || 1 || kind || depth ||
/// parent[4] || index[4] || chain[64] || key[66]`) carries no checksum,
/// authentication, or network byte. Verify expected full keys through a trusted
/// channel. Use [`Extended`] directly when envelope depth limits are not needed.
pub struct Node<K> {
    inner: Extended<K>,
    origin: Origin,
}

impl<K> Node<K> {
    /// Borrow the underlying key and chain code.
    pub const fn extended(&self) -> &Extended<K> {
        &self.inner
    }

    /// Number of derivation steps from the root (`0..=255`).
    pub const fn depth(&self) -> u8 {
        self.origin.depth
    }

    /// Complete child index including the hardened bit (`0` at the root).
    pub const fn index(&self) -> u32 {
        self.origin.index
    }

    /// Four-byte parent identifier prefix (`[0; 4]` at the root).
    pub const fn parent_fingerprint(&self) -> [u8; 4] {
        self.origin.parent
    }

    fn next_origin(&self, key: PublicKey, index: u32) -> Result<Origin> {
        let parent: [u8; 4] = identifier(key)[..4].try_into().unwrap();
        self.origin.next(parent, index).ok_or(Error::Depth)
    }

    fn write_envelope(&self, out: &mut [u8; 146], public: bool, key: &[u8; 66]) {
        Envelope {
            origin: self.origin,
            chain: &self.inner.chain,
            key,
        }
        .write(out, public);
    }
}

impl Node<SecretKey> {
    /// Create a depth-zero private node from 32..=64 seed bytes.
    pub fn master(seed: &[u8]) -> Result<Self> {
        Ok(Self {
            inner: Extended::master(seed)?,
            origin: Origin::default(),
        })
    }

    /// Derive a child node and record the parent fingerprint.
    #[cfg(feature = "std")]
    pub fn child(&self, index: u32) -> Result<Self> {
        let parent = self.inner.neuter();
        let origin = self.next_origin(parent.key, index)?;
        let inner = backend::with_global(|ctx, _| {
            self.inner.derive_with_parent(ctx, index, Some(&parent))
        })?;
        Ok(Self { inner, origin })
    }

    /// Derive a child node in a caller-owned context.
    pub fn child_in(&self, ctx: &Context<'_>, work: &mut Work, index: u32) -> Result<Self> {
        let parent = self.inner.neuter_in(ctx, work);
        let origin = self.next_origin(parent.key, index)?;
        let inner = self.inner.derive_with_parent(ctx, index, Some(&parent))?;
        Ok(Self { inner, origin })
    }

    /// Drop private material while preserving ancestry metadata.
    #[cfg(feature = "std")]
    pub fn neuter(&self) -> Node<PublicKey> {
        Node {
            inner: self.inner.neuter(),
            origin: self.origin,
        }
    }

    /// Drop private material in a caller-owned context.
    pub fn neuter_in(&self, ctx: &Context<'_>, work: &mut Work) -> Node<PublicKey> {
        Node {
            inner: self.inner.neuter_in(ctx, work),
            origin: self.origin,
        }
    }

    /// Import a 146-byte private envelope. Public envelopes are rejected.
    pub fn from_private(bytes: &[u8; 146]) -> Result<Self> {
        let fields = Envelope::decode(bytes, false).ok_or(Error::Envelope)?;
        let key = SecretKey::from_scalar_bytes(fields.key)?;
        Ok(Self {
            inner: Extended {
                key,
                chain: *fields.chain,
            },
            origin: fields.origin,
        })
    }

    /// Export plaintext secret material in the 146-byte envelope format.
    pub fn to_private(&self) -> SecretBytes<146> {
        let mut out = SecretBytes::new([0u8; 146]);
        let raw = self.inner.key.to_scalar_bytes();
        self.write_envelope(&mut out, false, &raw);
        out
    }
}

impl Node<PublicKey> {
    /// Derive a normal public child node and record the parent fingerprint.
    #[cfg(feature = "std")]
    pub fn child(&self, index: u32) -> Result<Self> {
        backend::with_global(|ctx, work| self.child_in(ctx, work, index))
    }

    /// Derive a normal public child node in a caller-owned context.
    pub fn child_in(&self, ctx: &Context<'_>, work: &mut Work, index: u32) -> Result<Self> {
        let origin = self.next_origin(self.inner.key, index)?;
        let inner = self.inner.child_in(ctx, work, index)?;
        Ok(Self { inner, origin })
    }

    /// Import a 146-byte public envelope. Private envelopes are rejected.
    #[cfg(feature = "std")]
    pub fn from_public(bytes: &[u8; 146]) -> Result<Self> {
        backend::with_global(|ctx, work| Self::from_public_in(ctx, work, bytes))
    }

    /// Import a 146-byte public envelope in a caller-owned context.
    pub fn from_public_in(ctx: &Context<'_>, work: &mut Work, bytes: &[u8; 146]) -> Result<Self> {
        let fields = Envelope::decode(bytes, true).ok_or(Error::Envelope)?;
        let sec1 = v6_packed_to_sec1(fields.key).ok_or(Error::Point)?;
        let key = ctx.parse_public_key_sec1(work, &sec1)?;
        Ok(Self {
            inner: Extended {
                key,
                chain: *fields.chain,
            },
            origin: fields.origin,
        })
    }

    /// Export a 146-byte public envelope preserving origin and chain code.
    pub fn to_public(&self) -> [u8; 146] {
        let mut out = [0u8; 146];
        let packed = v6_point_bytes(self.inner.key);
        self.write_envelope(&mut out, true, &packed);
        out
    }
}
