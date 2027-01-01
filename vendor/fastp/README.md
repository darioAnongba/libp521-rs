# fastp source pin

Source is [Anthropic note 000002](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000002-fast-p521-p384/code/small)
at `a9d52cd52f439085d5bcb306a8c318cd258878e9` under [MIT](LICENSE-MIT).

The vendored tree contains `rust/src` and `asm` with the AArch64 assembly
joined by the pinned `parts/join.sh`. Cargo uses a library-only manifest so
builds never fetch external sources or require a checkout of the notes.

Local additions to the upstream pin:
- One `include!("bridge.rs");` line at the end of `rust/src/public.rs` and
  re-exports of `Schnorr` and `SCHNORR_WORDS` in `rust/src/lib.rs`.
- `rust/src/bridge.rs`, which adds 256-bit-challenge 43-column Schnorr
  verification (`verify_short`, `rhs_short`), 8-column prepared verification
  (`verify_prepared_short`, `rhs_prepared_short`), 5-band short-challenge
  batch verification (`check_claims_short`), scalar 9×58 single-point
  decompression (`decompress_one`), and public point/tweak/scalar helpers.

Upstream proof claims do not extend to `bridge.rs`.
