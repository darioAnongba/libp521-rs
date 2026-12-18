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
for module in Field Shake Spec Packed ScalarBytes PackedBytes Drafts MuSigExtensions Adaptor; do
    lean -DwarningAsError=true --root="$ref/lean" -o "$tmp/$module.olean" "$ref/lean/$module.lean"
done
lean -DwarningAsError=true lean/Generator.lean
lean -DwarningAsError=true --root=lean -o "$tmp/Invariants.olean" lean/Invariants.lean
lean -DwarningAsError=true --run lean/Scalar.lean > "$tmp/scalar"
diff -u tests/vectors/scalar.txt "$tmp/scalar"
lean -DwarningAsError=true --root=lean -o "$tmp/Wire.olean" --run lean/Wire.lean > "$tmp/wire"
lean -DwarningAsError=true lean/Nonces.lean
diff -u tests/vectors/wire.txt "$tmp/wire"
# Check the full protocol model (including verification and failure paths)
# and the independent success-only packed arithmetic model.
for name in shake256 session preprocess tweaked adaptor hd; do
    for model in Vectors PackedVectors; do
        lean -DwarningAsError=true --run "$ref/lean/$model.lean" "$name" > "$tmp/$name"
        cmp "$tmp/$name" "$ref/testdata/packed66/$name.txt"
    done
    if [ "$name" = shake256 ]; then
        # The remaining rows use a short message outside the Go session API.
        head -n 6 "$tmp/$name" | diff -u tests/vectors/shake256.txt -
    else
        cmp "$tmp/$name" "tests/vectors/$name.txt"
    fi
done
