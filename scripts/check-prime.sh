#!/bin/sh
# Reuse the pinned Lucas certificate and its mathlib lock. Keep the
# ordinary arithmetic and draft checks independent of Lake and mathlib.
set -eu
ref=$(cd "${1:?pass a libp521 checkout}" && pwd)
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
. "$root/scripts/profile.sh"
cmp lean-toolchain "$ref/lean/lean-toolchain"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-prime.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
tmp=$(cd "$tmp" && pwd)
for module in Invariants Scalar Montgomery Inversion Jump Wide Products Convergence; do
    LEAN_PATH="$tmp" lean -DwarningAsError=true --root=lean -o "$tmp/$module.olean" "lean/$module.lean"
done

(
    cd "$ref/lean"
    lake exe cache get Mathlib.NumberTheory.LucasPrimality Mathlib.Tactic.ReduceModChar \
        Mathlib.Tactic.NormNum.Prime
    lake build PrimeN
    LEAN_PATH="$tmp" lake env lean -DwarningAsError=true "$root/lean/Prime.lean"
)
