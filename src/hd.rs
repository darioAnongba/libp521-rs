//! HD derivation. Indices are exact, including the hardened bit.
use super::{
    Error, PublicKey, Result, Scalar, SigningKey, VERSION,
    transcript::{expand, reduce},
    wire::{Envelope, Origin},
};
use crate::{SecretBytes, backend};

/// First hardened index.
pub const HARDENED: u32 = 1 << 31;

/// A key and its 64-byte chain code. A parent public node plus a
/// non-hardened child secret reveals the parent secret.
pub struct Extended<K> {
    /// Key for this node.
    pub key: K,
    /// Chain code used for child derivation.
    pub chain: [u8; 64],
}

fn split(tag: &str, parts: &[&[u8]]) -> (Scalar, [u8; 64]) {
    let block = SecretBytes::new(expand::<130>(tag, parts));
    (
        reduce(block[..66].try_into().unwrap()),
        block[66..].try_into().unwrap(),
    )
}
fn private(secret: Scalar, chain: [u8; 64]) -> Result<Extended<SigningKey>> {
    Ok(Extended {
        key: SigningKey::from_scalar(secret)?,
        chain,
    })
}

impl Extended<SigningKey> {
    /// Derive a root from 32 through 64 seed bytes.
    pub fn master(seed: &[u8]) -> Result<Self> {
        if !(32..=64).contains(&seed.len()) {
            return Err(Error::Seed);
        }
        let (d, c) = split("hd/master", &[seed]);
        private(d, c)
    }
    /// Drop private material while preserving the chain code.
    pub fn neuter(&self) -> Extended<PublicKey> {
        Extended {
            key: self.key.public_key(),
            chain: self.chain,
        }
    }
    /// Derive a normal or hardened child.
    pub fn child(&self, index: u32) -> Result<Self> {
        self.derive(index, || self.neuter())
    }

    fn derive(&self, index: u32, public: impl FnOnce() -> Extended<PublicKey>) -> Result<Self> {
        let (t, c) = if index >= HARDENED {
            split(
                "hd/hardened",
                &[&self.chain, &*self.key.to_bytes(), &index.to_be_bytes()],
            )
        } else {
            public().normal(index)
        };
        private(self.key.secret() + t, c)
    }
}
impl Extended<PublicKey> {
    fn normal(&self, index: u32) -> (Scalar, [u8; 64]) {
        split(
            "hd/normal",
            &[&self.chain, &self.key.to_bytes(), &index.to_be_bytes()],
        )
    }
    /// Derive a normal child without private material.
    pub fn child(&self, index: u32) -> Result<Self> {
        if index >= HARDENED {
            return Err(Error::Hardened);
        }
        let (t, chain) = self.normal(index);
        Ok(Self {
            key: PublicKey(backend::public_child(self.key.point(), t)?),
            chain,
        })
    }
}

/// Identifier for a candidate HD parent. A fingerprint is its first four
/// bytes. Neither field authenticates ancestry or includes the chain code.
pub fn identifier(key: PublicKey) -> [u8; 32] {
    expand("hd/id", &[&key.to_bytes()])
}

/// An extended key with serializable ancestry metadata.
///
/// The provisional 146-byte envelope has no authentication, checksum or
/// network field. Verify the expected full key through a trusted channel.
/// Use [Extended] directly for derivation without an envelope depth limit.
pub struct Node<K> {
    inner: Extended<K>,
    origin: Origin,
}

impl<K> Node<K> {
    /// Borrow the key and chain code.
    pub fn extended(&self) -> &Extended<K> {
        &self.inner
    }
    /// Number of derivation steps from the root.
    pub fn depth(&self) -> u8 {
        self.origin.depth
    }
    /// Complete child number, including the hardened bit. Zero at the root.
    pub fn index(&self) -> u32 {
        self.origin.index
    }
    /// Parent identifier prefix, zero at the root.
    pub fn parent_fingerprint(&self) -> [u8; 4] {
        self.origin.parent
    }

    fn next(&self, key: PublicKey, index: u32) -> Result<Origin> {
        let parent = identifier(key)[..4].try_into().unwrap();
        self.origin.next(parent, index).ok_or(Error::Depth)
    }

    fn parse(bytes: &[u8; 146], public: bool, parse: fn(&[u8; 66]) -> Result<K>) -> Result<Self> {
        let fields = Envelope::decode(bytes, public, VERSION).ok_or(Error::Envelope)?;
        let key = parse(fields.key)?;
        Ok(Self {
            inner: Extended {
                key,
                chain: *fields.chain,
            },
            origin: fields.origin,
        })
    }

    fn write(&self, out: &mut [u8; 146], public: bool, key: &[u8; 66]) {
        Envelope {
            origin: self.origin,
            chain: &self.inner.chain,
            key,
        }
        .write(out, public, VERSION);
    }
}

impl Node<SigningKey> {
    /// Create a depth-zero private node from 32 to 64 seed bytes.
    pub fn master(seed: &[u8]) -> Result<Self> {
        Ok(Self {
            inner: Extended::master(seed)?,
            origin: Origin::default(),
        })
    }
    /// Derive at exactly this index and record the parent fingerprint.
    pub fn child(&self, index: u32) -> Result<Self> {
        let parent = self.inner.neuter();
        let origin = self.next(parent.key, index)?;
        let inner = self.inner.derive(index, || parent)?;
        Ok(Self { origin, inner })
    }
    /// Remove private material, retaining the entire origin.
    pub fn neuter(&self) -> Node<PublicKey> {
        Node {
            origin: self.origin,
            inner: self.inner.neuter(),
        }
    }
    /// Import a private envelope. Public envelopes are rejected.
    pub fn from_private(bytes: &[u8; 146]) -> Result<Self> {
        Self::parse(bytes, false, SigningKey::from_bytes)
    }
    /// Export plaintext secret material. Protect it like a seed.
    pub fn to_private(&self) -> SecretBytes<146> {
        let mut out = SecretBytes::new([0; 146]);
        self.write(&mut out, false, &self.inner.key.to_bytes());
        out
    }
}

impl Node<PublicKey> {
    /// Derive a normal public child and record the parent fingerprint.
    pub fn child(&self, index: u32) -> Result<Self> {
        Ok(Self {
            origin: self.next(self.inner.key, index)?,
            inner: self.inner.child(index)?,
        })
    }
    /// Import a public envelope. Private envelopes are rejected.
    pub fn from_public(bytes: &[u8; 146]) -> Result<Self> {
        Self::parse(bytes, true, PublicKey::from_bytes)
    }
    /// Export a public envelope preserving the origin and chain code.
    pub fn to_public(&self) -> [u8; 146] {
        let mut out = [0; 146];
        self.write(&mut out, true, &self.inner.key.to_bytes());
        out
    }
}
