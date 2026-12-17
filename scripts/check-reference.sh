#!/bin/sh
# Usage: scripts/check-reference.sh /path/to/libp521
set -eu
ref=$(cd "${1:?pass a libp521 checkout}" && pwd)
rev=848ce8e45789d1e3e310203b5d0944752354abce
test "$(git -C "$ref" rev-parse HEAD)" = "$rev"
git -C "$ref" diff --exit-code HEAD -- lean testdata
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cd "$root"
export LEAN_PATH="$tmp"
for module in Field Shake Spec Packed ScalarBytes PackedBytes; do
    lean --root="$ref/lean" -o "$tmp/$module.olean" "$ref/lean/$module.lean"
done
lean -DwarningAsError=true --root=lean -o "$tmp/Invariants.olean" lean/Invariants.lean
lean -DwarningAsError=true --run lean/Wire.lean > "$tmp/wire"
diff -u tests/vectors/wire.txt "$tmp/wire"
lean --run "$ref/lean/PackedVectors.lean" > "$tmp/shake256"
cmp "$tmp/shake256" "$ref/testdata/packed66/shake256.txt"
for name in session preprocess tweaked adaptor; do
    lean --run "$ref/lean/PackedVectors.lean" "$name" > "$tmp/$name"
    cmp "$tmp/$name" "tests/vectors/$name.txt"
    cmp "$tmp/$name" "$ref/testdata/packed66/$name.txt"
done
# The remaining shake256 rows use a short message outside the Go session API.
head -n 6 "$tmp/shake256" | diff -u tests/vectors/shake256.txt -
