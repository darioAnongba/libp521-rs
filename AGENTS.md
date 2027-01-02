# Working on `secp521r1`

- Read `README.md` and `SECURITY.md` first. Keep the crate experimental
  (`publish = false`), proposal-agnostic, and tested with synthetic keys only.
- Default build (`std`, `asm`) implements `bip-schnorr-secp521r1` with zero
  Keccak and zero RustCrypto runtime dependencies. Keep `--no-default-features`
  compiling and passing tests in zero-alloc `no_std` with zero external
  dependencies (`fastp` is inlined under `src/fastp/`).
- Enforce `#![no_std]`, `#![deny(unsafe_code)]`, and `#![deny(missing_docs)]`
  at the crate root, keeping `unsafe` scoped strictly to `mod fastp`. Keep any
  `fastp` bridge additions minimal inside `src/fastp/bridge.rs` and document
  them in `src/fastp/README.md`.
- Keep secret scalars (`d`, `k`, unreleased `s`) on `fastp`'s fixed-base path
  (`secret_point`) and `scalar_sum`. Self-verify before releasing signatures.
- Keep `cshake`, `adaptor`, `musig2`, and `hd` opt-in behind feature flags.
  Never regenerate test vectors from Rust output; validate against the pinned
  official CSV vectors and upstream C/Go references.
- Run the full test, clippy, rustdoc, and dependency-tree checks from
  `CONTRIBUTING.md`. When modifying `src/scalar_bytes.rs`, `src/wire.rs`, or
  `src/sha256.rs`, re-run `scripts/check-lean.sh` so the `verify/lean/`
  extraction and Lean 4 proofs stay in sync. Distinguish local results, hosted
  CI, and formal proofs.
- Commit in small, atomic, single-topic commits using
  `<subsystem>: <imperative summary>` subjects (for example `secp521r1:`,
  `fastp:`, `ct:`, `test:`, `ci:`, `docs:`, `cleanup:`) and a concise body
  explaining what changed and why. Keep protocol/wire changes, optimizations,
  tests, CI, and documentation in separate commits (see `CONTRIBUTING.md`).
