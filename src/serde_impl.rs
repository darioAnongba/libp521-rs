//! Optional `serde` serialization for [`PublicKey`] and [`Signature`].
//!
//! Human-readable formats (JSON, TOML, YAML) use lowercase hex strings
//! (`132` chars for [`PublicKey`], `262` chars for [`Signature`]); compact
//! binary formats use fixed-length byte arrays (`66` and `131` bytes).
//! [`crate::SecretKey`] deliberately does not implement `Serialize` or
//! `Deserialize`.

use crate::{PublicKey, Signature, decode_hex_array, encode_hex_buf};
use core::fmt;
use serde::de::{self, Deserializer, SeqAccess, Visitor};
use serde::ser::Serializer;
use serde::{Deserialize, Serialize};

impl Serialize for PublicKey {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let bytes = self.to_bytes();
        if serializer.is_human_readable() {
            let mut buf = [0u8; 132];
            let s = encode_hex_buf(&bytes, &mut buf);
            serializer.serialize_str(s)
        } else {
            serializer.serialize_bytes(&bytes)
        }
    }
}

#[cfg(feature = "std")]
impl<'de> Deserialize<'de> for PublicKey {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct PkVisitor;

        impl<'de> Visitor<'de> for PkVisitor {
            type Value = PublicKey;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a 66-byte typed secp521r1 public key or 132-character hex string")
            }

            fn visit_str<E: de::Error>(self, v: &str) -> Result<Self::Value, E> {
                let bytes = decode_hex_array::<66>(v)
                    .map_err(|_| E::invalid_value(de::Unexpected::Str(v), &self))?;
                PublicKey::from_bytes(&bytes).map_err(E::custom)
            }

            fn visit_bytes<E: de::Error>(self, v: &[u8]) -> Result<Self::Value, E> {
                PublicKey::from_slice(v).map_err(E::custom)
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut bytes = [0u8; 66];
                for (i, dst) in bytes.iter_mut().enumerate() {
                    *dst = seq
                        .next_element()?
                        .ok_or_else(|| de::Error::invalid_length(i, &self))?;
                }
                if seq.next_element::<u8>()?.is_some() {
                    return Err(de::Error::invalid_length(67, &self));
                }
                PublicKey::from_bytes(&bytes).map_err(de::Error::custom)
            }
        }

        if deserializer.is_human_readable() {
            deserializer.deserialize_str(PkVisitor)
        } else {
            deserializer.deserialize_bytes(PkVisitor)
        }
    }
}

impl Serialize for Signature {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if serializer.is_human_readable() {
            let mut buf = [0u8; 262];
            let s = encode_hex_buf(&self.0, &mut buf);
            serializer.serialize_str(s)
        } else {
            serializer.serialize_bytes(&self.0)
        }
    }
}

impl<'de> Deserialize<'de> for Signature {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct SigVisitor;

        impl<'de> Visitor<'de> for SigVisitor {
            type Value = Signature;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a 131-byte secp521r1 signature or 262-character hex string")
            }

            fn visit_str<E: de::Error>(self, v: &str) -> Result<Self::Value, E> {
                let bytes = decode_hex_array::<131>(v)
                    .map_err(|_| E::invalid_value(de::Unexpected::Str(v), &self))?;
                Signature::from_bytes(&bytes).map_err(E::custom)
            }

            fn visit_bytes<E: de::Error>(self, v: &[u8]) -> Result<Self::Value, E> {
                Signature::from_slice(v).map_err(E::custom)
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut bytes = [0u8; 131];
                for (i, dst) in bytes.iter_mut().enumerate() {
                    *dst = seq
                        .next_element()?
                        .ok_or_else(|| de::Error::invalid_length(i, &self))?;
                }
                if seq.next_element::<u8>()?.is_some() {
                    return Err(de::Error::invalid_length(132, &self));
                }
                Signature::from_bytes(&bytes).map_err(de::Error::custom)
            }
        }

        if deserializer.is_human_readable() {
            deserializer.deserialize_str(SigVisitor)
        } else {
            deserializer.deserialize_bytes(SigVisitor)
        }
    }
}
