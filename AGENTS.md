# Working on p521-bitcoin

- Read README.md and SECURITY.md first. Keep the crate experimental and
  unpublished. Use synthetic inputs only.
- Keep framing and draw reduction in src/transcript.rs. Parse external
  scalars strictly. Preserve both signs and reject infinity.
- Keep deterministic MuSig2 entropy private to tests. Consume sessions by
  value on every attempt. Verify shares and signatures before release.
- Match the pinned draft. Never regenerate expectations from Rust output.
  For wire changes run scripts/check-reference.sh with the pinned checkout.
- Pair changes to modeled behavior with Lean and negative Rust tests.
  State proof assumptions explicitly. Avoid sorry, admit and new axioms.
- Run the checks in CONTRIBUTING.md. Report missing checks, distinguish
  local results from hosted CI and keep benchmarks reproducible.
