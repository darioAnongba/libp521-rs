# libp521-rs

[![Checks](https://github.com/darioAnongba/libp521-rs/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/darioAnongba/libp521-rs/actions/workflows/check.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue)](./LICENSE)

The `p521-bitcoin` Rust crate implements the [packed P-521 wallet drafts](https://github.com/Roasbeef/libp521/blob/a19d6d29309f57b46885c9ead8d6605faef9c403/docs/wiki/specs/packed.md).
Derive keys, sign messages and run a two-round MuSig2 session against the
same byte vectors as the Go and Lean implementations.

> [!WARNING]
> **Research only.** Use synthetic keys. These unaudited drafts can change
> incompatibly. Never use them to secure funds. P-521 is a classical curve.

All three drafts use [fastp](vendor/fastp/README.md) for P-521 arithmetic
and tiny-keccak for SHAKE256. The [RustCrypto wallet](interop/rustcrypto)
is a development dependency for differential tests and benchmarks.
There is no runtime backend selection. The crate uses `std` and enables
assembly on supported targets by default. Use `--no-default-features`
for portable fastp. See [build and memory notes](SECURITY.md#secret-dependent-control-flow).

**API change** — `SigningKey::to_bytes`, `AdaptorSecret::to_bytes` and
private `Node::to_private` now return `SecretBytes<N>`. Update explicit
`zeroize::Zeroizing<[u8; N]>` annotations. The new wrapper dereferences
to the same byte array and wipes its buffer on drop. Wire formats are unchanged.

The separate [draft 4 fastp experiment](interop/fastp/README.md) runs with
`no_std`, without an allocator or RustCrypto. It signs and verifies Schnorr
messages, derives private and public HD nodes, checks public children,
runs MuSig2 sessions and supports checked adaptor signatures.

## What works

| Protocol | Rust API | Reference check |
| --- | --- | --- |
| Keys | `SigningKey::generate`, `PublicKey::from_bytes`, `from_compressed` | Packed and compressed SEC1 round trips, malformed headers and scalar bounds |
| Schnorr | `SigningKey::sign`, `PublicKey::verify` | Odd-Y key and exact 132- or 131-byte signature |
| Batch verification | `batch::verify` | Mixed Schnorr and MuSig2 signatures, malformed inputs and invalid weights |
| Adaptor signatures | `SigningKey::pre_sign`, `PreSignature::adapt`, `extract` | Both commitment parities, completed signature and recovered secret |
| HD derivation | `Extended::master`, `child`, `neuter`, `Node` | Keys and chain codes along `m/7'/42/17`, watch-only derivation and provisional binary envelopes |
| MuSig2 | `Roster::new`, `sorted`, `start`, `Session::sign`, `verify_share`, `combine` | Ordered and sorted rosters, both nonce pairs, both shares and final signature |

## Choose a draft

The [Delving Bitcoin proposal](https://delvingbitcoin.org/t/3723) adapts
BIP 340, BIP 32 and BIP 327. Select the draft **before deriving a key**.
The crate root keeps the draft 4 API. All three modules can coexist in
one process and use distinct key, roster and session types.

| Rust module | Go and Lean pin | Scalar draws | Challenge | Final signature |
| --- | --- | --- | --- | --- |
| `v4` (default) | [`e364d0e`](https://github.com/Roasbeef/libp521/tree/e364d0ebb30a5dd95b92aaf2c6e1d36c87671b14) | All 528 bits | Full scalar | 132 bytes |
| `v5` | [`53f9847`](https://github.com/Roasbeef/libp521/tree/53f98476a83cc1d8c08920dbde0baa3b359eefb0) | All 528 bits | 256 bits | 131 bytes |
| `v6` | [`a19d6d2`](https://github.com/Roasbeef/libp521/tree/a19d6d29309f57b46885c9ead8d6605faef9c403) | Low 521 bits | 256 bits | 131 bytes |

Each draft binds its domain to every SHAKE256 request. Back up the draft
alongside the seed. The same seed yields three different wallets. A packed
point preserves Y parity in 66 bytes and carries no draft identifier.
Never retry verification under a different draft.

## Try it

```rust
use p521_bitcoin::v5::hd::{Extended, HARDENED};

fn main() -> Result<(), p521_bitcoin::Error> {
    let master = Extended::master(&[42; 64])?;
    let account = master.child(HARDENED + 7)?;
    let watch = account.neuter().child(42)?;
    let signer = account.child(42)?.key;
    let message = b"packed P-521";
    let signature = signer.sign(message, &[0; 32])?; // fixed test input
    assert_eq!(signature.len(), 131);
    watch.key.verify(message, &signature)
}
```

Run `cargo test --locked --release` with stable Rust. See
[the integration tests](tests/interop.rs) for a complete three-party round.

## Reusing a key

A signing key derives its public point on first use and keeps it for later
calls. For repeated signatures or verification under one key, opt into
a larger table of public multiples.

```rust
use p521_bitcoin::v4::SigningKey;

fn main() -> Result<(), p521_bitcoin::Error> {
    let key = SigningKey::from_bytes(&[1; 66])?;
    let verifier = key.prepare_verifier();
    for msg in [b"first".as_slice(), b"second"] {
        let sig = key.sign(msg, &[0; 32])?; // synthetic inputs only
        verifier.verify(msg, &sig)?;
    }
    Ok(())
}
```

`SigningKey::prepare_verifier` also accelerates Schnorr and adaptor signing
self-checks. A verifier without the secret key can call
`PublicKey::prepare_verifier`. For repeated MuSig2 combinations, call
`Roster::prepare_verifier` after applying tweaks. The table costs about
5.8 KiB per prepared key on every draft. For a single signature use
`PublicKey::verify` directly. See [setup costs and timings](BENCHMARKS.md).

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

Drafts 5 and 6 pack the response high bit into the commitment header.
The challenge always uses the original 66-byte commitment. MuSig2 nonce
pairs and adaptor pre-signatures remain 132 bytes. Draft 4 has an optional
[`CompactSignature`](src/compact.rs) transport by explicit agreement.
Repacking cannot convert signatures between drafts.

## Bitcoin experiments

[SHRINCSnet PR #120](https://github.com/shrincsnet/bitcoin-dev/pull/120)
proposes a packed draft 4 verifier. The [Schnorr tests](tests/shrincsnet.rs)
check its published positive and negative cases. CI also [replays 49
transactions](tests/tapscript.rs) and [mines Rust-signed spends](tests/tapscript/regtest.rs)
on an isolated node built from the pinned PR. See the
[regtest instructions](CONTRIBUTING.md#shrincsnet-regtest).

The existing
[BDK prototype](https://github.com/shrincsnet/bdk-dev/blob/feat/p2mr/crates/p521/src/lib.rs)
uses a separate x-only scheme with tagged SHA-512. This standalone crate
keeps transaction hashing, script checks and node interaction in tests.
See the [compatibility review](REVIEW.md) for scope and assumptions.

## Reproduce the checks

- [Rust and Go](tests/go.rs) derive the same keys and signatures in 33 cases per draft,
  then cosign over a local pipe with independent OS randomness.
- [Differential tests](tests/differential.rs) compare 99 deterministic wallet
  paths and run 36 mixed fastp and RustCrypto MuSig2 sessions across the drafts.
- [Lean](lean/README.md) checks selected protocol and arithmetic models,
  including [fastp draw reduction and weighted sums](lean/FastpBackend.lean).
  The reference checks cover [Montgomery arithmetic](lean/README.md#montgomery-conversion)
  and [scalar inversion](lean/README.md#scalar-inversion).
  The [inversion theorem](lean/Prime.lean) uses the certified prime order
  to prove that the word model rejects zero and inverts every other
  canonical scalar. Kani checks [wire conversions](verify/wire.rs) and [scalar operations](verify/scalar.rs)
  in the locked 64-bit RustCrypto reference. Separate [fastp harnesses](interop/fastp/src/proofs.rs)
  cover selected byte operations, including the scalar parser shared with this crate.
- [Arithmetic traces](lean/README.md#arithmetic-traces) compare each
  Montgomery row and SafeGCD batch with Lean on synthetic inputs.
- [Secret-flow checks](SECURITY.md#secret-dependent-control-flow) exercise
  an instrumented release build on Linux. Timing safety remains open.
- [Rust and C](interop/c) compare draft 4 signatures and HD envelopes
  and verify each other's two-party MuSig2 signatures.
- [Benchmarks](BENCHMARKS.md) compare Roasbeef's Go, Rearden's C and
  both ordinary and prepared Rust wallet calls on the same draft 4 inputs.

See [the setup instructions](CONTRIBUTING.md) for the pinned Go checkouts,
Lean toolchain and local commands.

[Contributing](CONTRIBUTING.md) · [Security](SECURITY.md) · [MIT](./LICENSE)
