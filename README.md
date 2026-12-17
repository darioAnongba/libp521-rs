# libp521-rs

[![Checks](https://github.com/darioAnongba/libp521-rs/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/darioAnongba/libp521-rs/actions/workflows/check.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue)](./LICENSE)

The `p521-bitcoin` Rust crate implements the [packed P-521 wallet draft](https://github.com/Roasbeef/libp521/blob/848ce8e45789d1e3e310203b5d0944752354abce/docs/wiki/specs/packed.md).
Derive keys, sign messages and run a two-round MuSig2 session against the
same byte vectors as the Go and Lean implementations.

> [!WARNING]
> **Research only.** Use synthetic keys. This unaudited draft can change
> incompatibly. Never use it to secure funds. P-521 is a classical curve.

## What works

| Protocol | Rust API | Reference check |
| --- | --- | --- |
| Schnorr | `SigningKey::sign`, `PublicKey::verify` | Odd-Y key and exact 132-byte signature |
| Batch verification | `batch::verify` | Mixed Schnorr and MuSig2 signatures, malformed inputs and invalid weights |
| Adaptor signatures | `SigningKey::pre_sign`, `PreSignature::adapt`, `extract` | Both commitment parities, completed signature and recovered secret |
| HD derivation | `Extended::master`, `child`, `neuter` | Private keys and chain codes along `m/7'/42`, public child at 42 |
| MuSig2 | `Roster::new`, `start`, `Session::sign`, `combine` | Aggregate key, both nonce pairs, both shares and final signature |

The [Delving Bitcoin proposal](https://delvingbitcoin.org/t/3723) adapts
BIP 340, BIP 32 and BIP 327. This crate pins **libp521/v4** at
[`848ce8e`](https://github.com/Roasbeef/libp521/tree/848ce8e45789d1e3e310203b5d0944752354abce).
A 66-byte point keeps Y parity in its top bit. SHAKE256 draws use all
528 bits before reduction. An HD expansion also supplies a 64-byte chain code.

The [BDK prototype](https://github.com/shrincsnet/bdk-dev/blob/feat/p2mr/crates/p521/src/lib.rs)
uses x-only keys and different hashes. Equal byte lengths do not imply
compatibility. This crate has no consensus, script or wallet integration.

## Try it

```rust
use p521_bitcoin::hd::{Extended, HARDENED};

fn main() -> Result<(), p521_bitcoin::Error> {
    let master = Extended::master(&[42; 64])?;
    let account = master.child(HARDENED + 7)?;
    let watch = account.neuter().child(42)?;
    let signer = account.child(42)?.key;
    let message = b"packed P-521";
    let signature = signer.sign(message, &[0; 32])?; // fixed test input
    watch.key.verify(message, &signature)
}
```

Run `cargo test --locked --release` with stable Rust. See
[the integration tests](tests/interop.rs) for a complete three-party round.

## Protocol boundaries

MuSig2 supports ordered additive tweaks and three nonce modes. Start with
`Roster::start` for a known 32-byte message, `Roster::preprocess` for a known
roster or `Reservation::new` before the roster is available. Each draws fresh
OS randomness. Claiming and signing consume their inputs even on failure.
Check the roster, tweaks, aggregate key and message before signing.

Use `batch::verify` only on public inputs. Multi-signature batches use fresh
random weights and probabilistic verification. Adaptor completion reveals
the dedicated adaptor secret to anyone holding both signatures. Extended-key
envelopes remain outside the API.

## Reproduce the checks

- [Rust and Go](tests/go.rs) derive the same keys and signatures in 33 cases,
  then cosign over a local pipe with independent OS randomness.
- [Lean](lean/README.md) connects the byte model to the pinned specification
  and checks algebraic equations under explicit assumptions. The proofs
  cover selected models. Rust correctness and timing safety remain open.
- [Benchmarks](BENCHMARKS.md) compare seven wallet operations on the same host.

See [the setup instructions](CONTRIBUTING.md) for the pinned Go checkout,
Lean toolchain and local commands.

[Contributing](CONTRIBUTING.md) · [Security](SECURITY.md) · [MIT](./LICENSE)
