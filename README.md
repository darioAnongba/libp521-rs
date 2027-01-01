# `secp521r1`

Fast, `no_std`-compatible Schnorr signatures over **secp521r1 (NIST P-521)**,
implementing `bip-schnorr-secp521r1` on top of an inlined
[`fastp`](src/fastp/README.md) arithmetic engine
([Anthropic note 000002](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000002-fast-p521-p384)).

> **Status:** Experimental (`publish = false`). Use synthetic test keys only
> until `bip-schnorr-secp521r1` stabilizes and an independent security audit
> has been completed.

## Highlights

- **Exact `bip-schnorr-secp521r1` wire format:** 66-byte typed public keys
  (`0x08..=0x0B`, including valid `x = 0`), 66-byte typed secret keys
  (`0x10`/`0x14`), 131-byte signatures (`0x18..=0x1F`), and SEC 1 67-byte
  compressed conversions.
- **Zero Keccak and minimal dependencies:** Default features (`std`, `asm`)
  use an internal FIPS 180-4 SHA-256 / `xSHA256` / RFC 8439 ChaCha20
  implementation — the only runtime dependency is `getrandom`. Under
  `--no-default-features` (`no_std`, zero allocation), the crate has **zero
  external dependencies**.
- **High-speed verification and batching:**
  - Single verification uses a 6-tooth 43-column comb for the 256-bit
    challenge `e` (`258` doublings total) and **zero field square roots**.
  - Prepared verification (`Verifier`) uses an 8-column dual comb (**8
    doublings total**, zero square roots).
  - `batch::verify` / `batch::verify_encoded` use SHA-256 + ChaCha20 128-bit
    randomizers, 16-point batched decompression, and a 5-band (440-bit)
    positive-weight multi-scalar comb specialized for 256-bit challenges.
- **Scoped `unsafe` and strict docs:** `#![deny(unsafe_code)]` and
  `#![deny(missing_docs)]` at the crate root; all protocol, wire, hash, and
  extension modules are 100% safe Rust, with `unsafe` confined strictly to the
  inlined `src/fastp/` arithmetic engine.
- **Ecosystem traits and opt-in extensions:** `Display`/`FromStr` (hex),
  `Ord`/`Hash`, and `TryFrom` on public types; opt-in `serde`, `rand-core`,
  `cshake` (`cSHAKE128` / block-padded `SHAKE128`), and experimental
  `adaptor`/`musig2`/`hd` (`experimental`), all disabled by default.

## Apple M4 Pro Performance

Apples-to-apples comparison on Apple M4 Pro (`arm64`, macOS, `rustc 1.99.0`
vs Apple Clang `21.0.0 -O3`, best of 7 rounds × 40 × 64 distinct keys,
microseconds per signature; lower is better). See [BENCHMARKS.md](BENCHMARKS.md)
for full methodology, medians, and Criterion numbers.

| Operation (µs/sig) | C `libsecp256k1` (BIP 340) | RustCrypto `p521` `0.14` | C `libsecp521r1` (`56913fb`) | Rust `secp521r1` (portable) | **Rust `secp521r1` (`asm`)** |
| --- | ---: | ---: | ---: | ---: | ---: |
| Key parse (single) | 2.10 | 9.03 | 6.50 | 5.40 | **5.43** |
| Verify (cached key) | 12.67 | 316.62 | 57.22 | 63.01 | **40.20** |
| Parse + verify | 14.82 | ~325.6 | 64.19 | 68.72 | **46.13** *(3.11×)* |
| Verify (`Verifier` prepared) | — | — | — | 24.85 | **15.89** *(1.25×)* |
| Sign + self-verify | 8.74\* | >390 | 88.64 | 93.54 | **56.67** |
| Sign (prepared self-verify) | — | — | — | 65.67 | **39.66** |
| Batch-64 distinct (cached) | — | — | 34.06 | 24.36 | **19.13** |
| Batch-64 distinct (parse+verify) | 14.82\* | — | 40.59 | 29.88 | **23.61** *(1.59×)* |
| Batch-64 same-key (cached) | — | — | — | 15.10 | **11.96** *(0.94×)* |

\*`libsecp256k1` sign omits self-verify; `libsecp256k1` row for Batch-64 shows
single BIP 340 parse+verify (`14.82 µs`) as the reference baseline.

## Quick start (`std`)

```rust
use secp521r1::{PublicKey, SecretKey, batch};

let sk = SecretKey::generate()?;
let pk = sk.public_key();
let msg = b"hello secp521r1";

// Sign with fresh OS auxiliary randomness (default xSHA256) and self-verify.
let sig = sk.sign(msg)?;
pk.verify(msg, &sig)?;

// Prepare a reusable verifier for keys checked repeatedly (~220 KiB table).
let verifier = pk.prepare_verifier();
verifier.verify(msg, &sig)?;

// Batch-verify multiple signatures with 128-bit ChaCha20 randomizers.
batch::verify(&[batch::Item {
    key: pk,
    message: msg,
    signature: &sig,
}])?;

// Wire encodings (66-byte typed public key, 131-byte signature).
let pk_bytes: [u8; 66] = pk.to_bytes();
let sig_bytes: [u8; 131] = sig.to_bytes();
assert_eq!(PublicKey::from_bytes(&pk_bytes)?, pk);
# Ok::<(), secp521r1::Error>(())
```

## `no_std` usage (zero heap allocation)

Disable default features (`default-features = false`; optionally add `asm` for
AArch64/x86-64 assembly) and provide caller-owned table buffers:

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

## Feature flags

| Feature | Default | Dependencies added | Description |
| --- | :---: | --- | --- |
| `std` | yes | `getrandom` | Global lazy context, TLS scratch space, `SecretKey::generate`, `SecretKey::sign` |
| `asm` | yes | *(none)* | AArch64 NEON/SVE2 and x86-64 MULX/AVX2/AVX-512 IFMA assembly in `fastp` |
| `alloc` | via `std` | *(none)* | Heap-allocated [`Verifier`] and unbounded `batch::verify` / `batch::verify_encoded` |
| `fixed-x18` | no | *(none)* | Reserve AArch64 `x18` register (`-Zfixed-x18` / shadow call stacks) |
| `cshake` | no | `tiny-keccak` | Optional `cSHAKE128` and block-padded `SHAKE128` signing cXOFs per BIP |
| `serde` | no | `serde` | `Serialize`/`Deserialize` for `PublicKey` and `Signature` (hex/bytes, `no_std`) |
| `rand-core` | no | `rand_core` | `generate_with_rng` and `sign_with_rng` for `rand_core` CSPRNGs (`no_std`) |
| `adaptor` | no | *(none)* | Experimental Schnorr adaptor signatures (`xSHA256`, 132B pre-sigs -> 131B sigs) |
| `musig2` | no | `alloc`, `tiny-keccak` | Experimental ordered MuSig2 multi-signatures (non-standardized) |
| `hd` | no | `tiny-keccak` | Experimental HD key derivation and 146B envelopes (non-standardized) |
| `experimental` | no | `adaptor`, `musig2`, `hd` | Umbrella feature enabling all three experimental modules |

## Wire format summary (`bip-schnorr-secp521r1`)

Header byte bits: `000 [has_s:4] [has_p:3] [s_520:2] [y_0:1] [x_520:0]`

| Object | Size | Header range | Notes |
| --- | ---: | --- | --- |
| Public key | 66 B | `0x08..=0x0B` | `x = 0` is valid (`0x08\|\|0^65`, `0x0A\|\|0^65`); `0x00^66` is invalid |
| Secret key | 66 B | `0x10`, `0x14` | `1 <= d < n`; raw 66 B scalar is used inside `t = d XOR mask` |
| Signature | 131 B | `0x18..=0x1F` | `h \|\| x(R)[1..66] \|\| s[1..66]`; `R` header is `h & 0x0B`, `0 <= s < n` |

## Testing & Verification

- Official `bip-schnorr-secp521r1` vectors: all **103** Schnorr vectors
  (`xSHA256`, `cSHAKE128`, `SHAKE128`, invalid secret keys, invalid
  signatures, `k = 0 / x = 0`) and all **13** point edge-case vectors.
- Automated bidirectional cross-verification in CI against:
  - Official Python reference (`BitcoinWaystone/bips` PR #3, `32ad551193`),
  - C [`rbitcoin-org/libsecp521r1`](https://github.com/rbitcoin-org/libsecp521r1)
    (`56913fb391`) across `xSHA256`, `cSHAKE128`, `SHAKE128`, single, and
    `Batch-64`, and
  - Go [`Roasbeef/libp521`](https://github.com/Roasbeef/libp521) (`47c384f558`)
    across core Schnorr and opt-in `experimental` (`adaptor`, `musig2`, `hd`).
- Kani symbolic proofs (`verify/proofs.rs`) covering `scalar_bytes.rs`,
  `wire.rs`, `signs43`, and 5-band batch signed-digit encodings, plus Linux
  x86-64 and ARM64 Valgrind Memcheck secret-flow checks (normal and ThinLTO).

See [SECURITY.md](SECURITY.md), [BENCHMARKS.md](BENCHMARKS.md), and
[CONTRIBUTING.md](CONTRIBUTING.md) for security boundaries, secret-flow
checks, and reproduction steps.

## License

MIT — see [LICENSE](LICENSE).
