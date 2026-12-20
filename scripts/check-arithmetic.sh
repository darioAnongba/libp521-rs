#!/bin/sh
# Trace the locked loops in a disposable package. Only the case lines
# from Lean reach the driver. Keep the expected states separate.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-arithmetic.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
for module in Invariants Scalar Montgomery Inversion Jump Wide Products; do
    lean -DwarningAsError=true --root=lean -o "$tmp/$module.olean" "lean/$module.lean"
done
lean -DwarningAsError=true --run lean/Trace.lean > "$tmp/expected"
grep '^case ' "$tmp/expected" > "$tmp/inputs"
python3 verify/backend.py traces "$tmp"
cargo run --manifest-path "$tmp/Cargo.toml" --frozen --release --example trace \
    < "$tmp/inputs" > "$tmp/actual"
diff -u "$tmp/expected" "$tmp/actual"
echo "Matched $(grep -c '^case ' "$tmp/inputs") arithmetic traces against Lean"
