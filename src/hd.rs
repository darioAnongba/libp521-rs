//! Draft 4 HD derivation. Indices are exact, including the hardened bit.
use super::{
    Error, Point, PublicKey, Result, Scalar, SigningKey,
    transcript::{expand, reduce},
};
use zeroize::Zeroizing;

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
    let block = Zeroizing::new(expand::<130>(tag, parts));
    (
        reduce(block[..66].try_into().unwrap()),
        block[66..].try_into().unwrap(),
    )
}
fn private(secret: Scalar, chain: [u8; 64]) -> Result<Extended<SigningKey>> {
    let bytes = Zeroizing::new(secret.to_bytes().into());
    Ok(Extended {
        key: SigningKey::from_bytes(&bytes)?,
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
        let (t, c) = if index >= HARDENED {
            split(
                "hd/hardened",
                &[&self.chain, &*self.key.to_bytes(), &index.to_be_bytes()],
            )
        } else {
            self.neuter().normal(index)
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
            key: PublicKey::finite(self.key.point() + Point::GENERATOR * t)?,
            chain,
        })
    }
}
