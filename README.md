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
| Keys | `SigningKey::generate`, `PublicKey::from_bytes`, `from_compressed` | Packed and compressed SEC1 round trips, malformed headers and scalar bounds |
| Schnorr | `SigningKey::sign`, `PublicKey::verify` | Odd-Y key and exact 132-byte signature |
| Batch verification | `batch::verify` | Mixed Schnorr and MuSig2 signatures, malformed inputs and invalid weights |
| Adaptor signatures | `SigningKey::pre_sign`, `PreSignature::adapt`, `extract` | Both commitment parities, completed signature and recovered secret |
| HD derivation | `Extended::master`, `child`, `neuter`, `Node` | Keys and chain codes along `m/7'/42`, watch-only derivation and provisional binary envelopes |
| MuSig2 | `Roster::new`, `sorted`, `start`, `Session::sign`, `verify_share`, `combine` | Ordered and sorted rosters, both nonce pairs, both shares and final signature |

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
Check the roster, tweaks, aggregate key and message before signing. Send
nonce pairs and shares in the order returned by `Roster::signing_keys`.

Use `batch::verify` only on public inputs. Multi-signature batches use fresh
random weights and probabilistic verification. Adaptor completion reveals
the dedicated adaptor secret to anyone holding both signatures. Use
`hd::Node` for the provisional 146-byte private or public envelope. It has
no checksum, network identifier or authentication.

Draft 4 signatures are always 132 bytes. The optional
[`CompactSignature`](src/compact.rs) transport is a local experiment.
Only use it by explicit agreement and restore the original bytes before
verification. See the [compatibility review](REVIEW.md) for the design
choices discussed on Delving Bitcoin.

## Reproduce the checks

- [Rust and Go](tests/go.rs) derive the same keys and signatures in 33 cases,
  then cosign over a local pipe with independent OS randomness.
- [Lean](lean/README.md) checks selected protocol and arithmetic models.
  Kani checks [wire conversions](verify/wire.rs) and [scalar operations](verify/scalar.rs)
  in Rust, including the locked RustCrypto backend on 64-bit targets.
- [Secret-flow checks](SECURITY.md#secret-dependent-control-flow) exercise
  an instrumented release build on Linux. Timing safety remains open.
- [Benchmarks](BENCHMARKS.md) compare seven wallet operations on the same host.

See [the setup instructions](CONTRIBUTING.md) for the pinned Go checkout,
Lean toolchain and local commands.

[Contributing](CONTRIBUTING.md) · [Security](SECURITY.md) · [MIT](./LICENSE)
