# Security

This crate is experimental (`publish = false`) and has **not** undergone an
independent security audit. Use synthetic test keys only.

Report suspected vulnerabilities privately via
[GitHub Security Advisories](https://github.com/darioAnongba/libp521-rs/security/advisories/new)
with the commit hash, affected invariant, and a synthetic reproducer.

## Threat model and side-channel boundaries

- **Release builds required:** Always build in optimized release mode (or set
  `opt-level = 3` and `overflow-checks = false` on `secp521r1` in dev profiles).
  Debug builds and overflow checks can introduce secret-dependent branches and
  retain secrets on the stack. See [`src/fastp/README.md`](src/fastp/README.md)
  for AArch64 `x18` (`fixed-x18`), fat LTO, and alternate signal stack notes.
- **Secret vs public operations:**
  - Secret keys, signing nonces, unreleased signature responses (`s`), and
    watch-only HD child offsets run on `fastp`'s constant-time fixed-base path
    (`secret_point`) and constant-time scalar addition/multiplication
    (`scalar_sum`).
  - Public verification (`verify`, `Verifier::verify`, `batch::verify`),
    public key parsing, and public tweaking are **variable time** and operate
    only on public inputs.
  - Signing self-verifies `s*G == R + e*P` before returning a signature while
    keeping `s` on the secret fixed-base path through the constant-time point
    comparison.
- **Zeroization:** Secret keys, nonces, masked secrets, and internal SHA-256
  nonce derivation states are wrapped in `fastp::Secret` volatile-zeroing
  buffers. Moves, copies, compiler temporaries, caller input buffers, and
  `tiny-keccak` states (when optional `cshake`/`musig2`/`hd` features are
  enabled) may still retain traces in memory.
- **Bridge caveat:** `src/fastp/bridge.rs` uses pinned `fastp` internals and
  is **not** covered by upstream Anthropic note 000002 proofs or the Lean 4
  protocol proofs below (though `verify/proofs.rs` symbolically verifies
  `wire.rs`, `scalar_bytes.rs`, `signs43`, and the 5-band batch signed-digit
  encodings with Kani).
- **Batch verification:** `batch::verify` / `batch::verify_encoded` are for
  public inputs only and are probabilistic (false-accept probability at most
  `2^-128` under SHA-256 + ChaCha20 randomizers). Verify individually to locate
  a failing signature.

## Opt-in experimental modules

The `adaptor`, `musig2`, and `hd` modules are **not** standardized by
`bip-schnorr-secp521r1` and are disabled by default:

- **`musig2`:** Security proofs for MuSig2 with 256-bit challenges over a
  521-bit curve remain open in the literature. Authenticate the roster, order,
  tweaks, aggregate key, and message out of band. Never fork, snapshot, or
  roll back a live [`Reservation`] or [`Session`]: Rust ownership prevents
  in-process reuse, not process rollback.
- **`adaptor`:** Publishing a completed signature alongside its pre-signature
  reveals the [`AdaptorSecret`] by design. Always use a dedicated scalar, never
  a signing key or HD derivation scalar.
- **`hd`:** Extended public keys combined with any non-hardened child secret
  reveal the parent secret. The 146-byte envelope carries no checksum,
  authentication, or network byte; private envelopes contain plaintext secret
  material.

## Secret-flow checks (Valgrind Memcheck)

On Linux (x86-64 or ARM64) with Valgrind, its headers, and a C compiler:

```sh
scripts/check-ct.sh
CARGO_PROFILE_RELEASE_LTO=thin scripts/check-ct.sh
```

The harness verifies negative controls (Memcheck must catch an intentional
secret-dependent branch and secret-indexed memory load), then marks synthetic
secret keys, auxiliary randomness, adaptor secrets, HD seeds, and MuSig2
entropy undefined and exercises portable Rust signing and protocol paths in
release mode. It confirms taint stays confined to secret response payloads and
bit 2 (`0x04`, `s_520`) of the 131-byte signature header while public points
and remaining header bits stay defined.

Memcheck tests executed branches and memory addresses for the tested compiler
and target; it does not certify constant-time execution or cover assembly
paths, microarchitectural effects, or operand-dependent instruction latency.

## Formal verification (Lean 4 and Kani)

- **Lean 4 protocol equivalence (`verify/lean/`, `scripts/check-lean.sh`):**
  Extracts the exact production safe Rust modules (`src/scalar_bytes.rs`,
  `src/wire.rs`, and `src/sha256.rs`) via `cargo-hax into lean` (`charon` +
  `aeneas`) and proves them equivalent to the unmodified `WaystoneWire`,
  `WaystoneHash`, `WaystoneGroup`, and `WaystoneDecision` specs from
  [`Roasbeef/libp521`](https://github.com/Roasbeef/libp521) (`47c384f558`).
  This covers canonical field/scalar checks, typed/SEC 1/secret/signature wire
  codecs, SHA-256 compression/padding/chunking, BIP 340 tagged challenge
  hashing, and top-level verifier acceptance matching
  `P521.Waystone.Refinement.concrete`. All theorems are checked with zero
  `sorry`, zero `bv_decide`/`native_decide`, and an automated `collectAxioms`
  audit allowing only Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Kani bounded proofs (`verify/proofs.rs`, `scripts/check-kani.sh`):**
  Symbolically checks `scalar_bytes.rs`, `wire.rs`, and the `src/fastp/bridge.rs`
  signed-digit comb encodings (`signs43` and 5-band batch encodings).
- **What stays outside the formal models:** `src/fastp/` curve/field arithmetic
  and assembly (abstracted by `CurveOracle` in Lean and tested by differential
  tests, ASan libFuzzer, Valgrind Memcheck, and Python/C/Go interop CI), the
  `hax`/`charon`/`aeneas` extraction frontend, and `rustc`/LLVM code
  generation.
