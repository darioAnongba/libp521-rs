<div align="center">
  <h1>secp521r1</h1>

  <p>
    <strong>Fast, <code>no_std</code> Schnorr signatures over NIST P-521</strong>
  </p>

  <p>
    <a href="https://github.com/darioAnongba/libp521-rs/actions/workflows/check.yml"><img alt="CI" src="https://github.com/darioAnongba/libp521-rs/actions/workflows/check.yml/badge.svg"/></a>
    <a href="LICENSE"><img alt="MIT Licensed" src="https://img.shields.io/badge/license-MIT-blue.svg"/></a>
    <a href="Cargo.toml"><img alt="Rust 1.89+" src="https://img.shields.io/badge/rust-1.89%2B-lightgrey.svg"/></a>
    <a href="https://github.com/BitcoinWaystone/bips/pull/3"><img alt="bip-schnorr-secp521r1" src="https://img.shields.io/badge/BIP-bip--schnorr--secp521r1-orange.svg"/></a>
  </p>
</div>

`secp521r1` is a fast, `no_std`-compatible Rust library for Schnorr signatures
over NIST P-521, implementing the
[`bip-schnorr-secp521r1`](https://github.com/BitcoinWaystone/bips/pull/3) draft.

> **Experimental:** This crate is not published yet (`publish = false`) and has
> not been audited. Use synthetic test keys only until the spec stabilizes and
> an independent security audit is complete.

## Why `secp521r1`

- **Aligned to the spec:** Passes all official `bip-schnorr-secp521r1` test
  vectors and cross-verifies in CI against the Python reference, C
  (`libsecp521r1`), and Go (`libp521`).
- **Fast verification and batching:** Built on an inlined version of Anthropic's
  fast P-521 engine (`src/fastp/`), with prepared verifiers for repeated checks
  and fast batch verification. See [BENCHMARKS.md](BENCHMARKS.md) for Apple M4
  Pro and Linux x86-64 numbers.
- **Minimal dependencies:** Zero external dependencies in `no_std` builds;
  default `std` builds only depend on `getrandom`.
- **Safe public API:** All protocol, hashing, and encoding code is safe Rust;
  `unsafe` code and optional assembly are isolated inside `src/fastp/`.
- **Ecosystem ready:** Includes standard traits (`Display`, `FromStr`, `Ord`,
  `Hash`, `TryFrom`) plus opt-in `serde` and `rand_core` support.

## Quick start

```rust
use secp521r1::{PublicKey, SecretKey, batch};

let sk = SecretKey::generate()?;
let pk = sk.public_key();
let msg = b"hello secp521r1";

// Sign with fresh OS randomness and verify.
let sig = sk.sign(msg)?;
pk.verify(msg, &sig)?;

// Reuse a prepared verifier when checking many signatures for the same key.
let verifier = pk.prepare_verifier();
verifier.verify(msg, &sig)?;

// Batch-verify multiple signatures together.
batch::verify(&[batch::Item {
    key: pk,
    message: msg,
    signature: &sig,
}])?;

// Serialize and parse keys (66 bytes) and signatures (131 bytes).
let pk_bytes: [u8; 66] = pk.to_bytes();
let sig_bytes: [u8; 131] = sig.to_bytes();
assert_eq!(PublicKey::from_bytes(&pk_bytes)?, pk);
# Ok::<(), secp521r1::Error>(())
```

## Using in `no_std` (no heap allocation)

Disable default features (`default-features = false`, optionally adding `asm`
for AArch64/x86-64 assembly) and supply caller-owned buffers:

```rust
use secp521r1::{BASE_WORDS, BaseContext, EXTEND_WORDS, SecretKey, Work};

let mut base_words = [0u64; BASE_WORDS];
let mut extend_words = [0u64; EXTEND_WORDS];
let mut work = Work::new(); // ~70 KiB; prefer static or Box

let base = BaseContext::new(&mut base_words, &mut work)?;
let ctx = base.extend(&mut extend_words, &mut work)?;

let sk = SecretKey::from_scalar_bytes(&[1u8; 66])?;
let pk = ctx.public_key(&mut work, &sk);
let sig = ctx.sign(&mut work, &sk, b"no_std", &[0u8; 32])?;
ctx.verify(&mut work, &pk, b"no_std", &sig)?;
# Ok::<(), secp521r1::Error>(())
```

## Cargo features

| Feature | Default | Description |
| --- | :---: | --- |
| `std` | yes | Global context, OS randomness (`SecretKey::generate`, `SecretKey::sign`) |
| `asm` | yes | AArch64 and x86-64 assembly acceleration |
| `alloc` | via `std` | Heap-allocated `Verifier` and unbounded batch verification |
| `fixed-x18` | no | Reserve AArch64 `x18` register (`-Zfixed-x18` / shadow call stacks) |
| `serde` | no | `Serialize`/`Deserialize` for `PublicKey` and `Signature` (`no_std`) |
| `rand-core` | no | `generate_with_rng` and `sign_with_rng` for `rand_core` RNGs (`no_std`) |
| `cshake` | no | Optional `cSHAKE128` and `SHAKE128` signing modes from the BIP |
| `experimental` | no | Opt-in non-standardized extensions (`adaptor`, `musig2`, `hd`) |

## Further reading

- **[BENCHMARKS.md](BENCHMARKS.md)** — Apple M4 Pro and Linux x86-64 timings and
  methodology.
- **[SECURITY.md](SECURITY.md)** — Threat model, constant-time Valgrind checks,
  Lean 4 and Kani formal verification, and experimental caveats.
- **[CONTRIBUTING.md](CONTRIBUTING.md)** — Running tests, cross-implementation
  checks, Lean 4 and Kani proofs, and fuzz targets.
- **[`bip-schnorr-secp521r1`](https://github.com/BitcoinWaystone/bips/pull/3)** —
  Full wire format and protocol specification.

## License

MIT — see [LICENSE](LICENSE).
