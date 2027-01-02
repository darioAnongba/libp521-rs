#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LEAN_CRATE="$ROOT/verify/lean"
LEAN_PROJECT="$LEAN_CRATE/proofs/lean"

for tool in cargo-hax lake; do
    if ! command -v "$tool" >/dev/null 2>&1; then
        echo "error: required tool '$tool' not found on PATH" >&2
        exit 1
    fi
done

echo "==> Checking formatting of verify/lean/src/lib.rs"
rustfmt --edition=2024 --check "$LEAN_CRATE/src/lib.rs"

echo "==> Re-extracting production Rust modules with cargo-hax into lean"
(cd "$LEAN_CRATE" && cargo-hax into lean)

echo "==> Checking extracted Lean matches checked-in files"
if git -C "$ROOT" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    git -C "$ROOT" diff --exit-code -- \
        verify/lean/proofs/lean/Secp521r1LeanCheck/Extraction \
        verify/lean/proofs/lean/Secp521r1LeanCheck/Assumptions \
        verify/lean/proofs/lean/Secp521r1LeanCheck.lean
    untracked="$(git -C "$ROOT" ls-files --others --exclude-standard -- \
        verify/lean/proofs/lean/Secp521r1LeanCheck/Extraction \
        verify/lean/proofs/lean/Secp521r1LeanCheck/Assumptions)"
    if [ -n "$untracked" ]; then
        echo "error: untracked generated files in Extraction/Assumptions:" >&2
        echo "$untracked" >&2
        exit 1
    fi
fi

echo "==> Scanning Verification/ for forbidden tactics or declarations"
VERIF_DIR="$LEAN_PROJECT/Secp521r1LeanCheck/Verification"
if grep -rnE '(^|[[:space:][:punct:]])(sorry|admit|bv_decide|native_decide)([[:space:][:punct:]]|$)' "$VERIF_DIR"; then
    echo "error: forbidden tactic or placeholder found in Verification/" >&2
    exit 1
fi
if grep -rnE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+|local[[:space:]]+)?axiom[[:space:]]' "$VERIF_DIR"; then
    echo "error: custom axiom declaration found in Verification/" >&2
    exit 1
fi

echo "==> Building Lean 4 proofs and running kernel axiom audit"
(cd "$LEAN_PROJECT" && lake build)

echo "Lean 4 verification passed (0 sorry, standard kernel axioms only)."
