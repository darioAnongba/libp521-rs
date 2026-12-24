#!/bin/sh
# Usage: scripts/check-reference.sh /path/to/libp521
set -eu
ref=$(cd "${1:?pass a libp521 checkout}" && pwd)
root=$(cd "$(dirname "$0")/.." && pwd)
. "$root/scripts/profile.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cd "$root"
export LEAN_PATH="$tmp"
for module in Field Shake Spec Packed ScalarBytes PackedBytes Drafts MuSigExtensions Adaptor; do
    lean -DwarningAsError=true --root="$ref/lean" -o "$tmp/$module.olean" "$ref/lean/$module.lean"
done
if [ "$draft" != v4 ]; then
    lean -DwarningAsError=true --root="$ref/lean" -o "$tmp/Compact.olean" "$ref/lean/Compact.lean"
fi
lean -DwarningAsError=true --root=lean -o "$tmp/Generator.olean" lean/Generator.lean
lean -DwarningAsError=true lean/Verifier.lean
lean -DwarningAsError=true --root="lean/$draft" -o "$tmp/Rules.olean" "lean/$draft/Rules.lean"
lean -DwarningAsError=true --root=lean -o "$tmp/Invariants.olean" lean/Invariants.lean
lean -DwarningAsError=true --root=lean -o "$tmp/Scalar.olean" lean/Scalar.lean
lean -DwarningAsError=true --root=lean -o "$tmp/Montgomery.olean" lean/Montgomery.lean
lean -DwarningAsError=true --root=lean -o "$tmp/Inversion.olean" lean/Inversion.lean
lean -DwarningAsError=true --root=lean -o "$tmp/Jump.olean" lean/Jump.lean
lean -DwarningAsError=true --root=lean -o "$tmp/Wide.olean" lean/Wide.lean
lean -DwarningAsError=true lean/Products.lean
lean -DwarningAsError=true lean/Convergence.lean
lean -DwarningAsError=true --run lean/ScalarVectors.lean > "$tmp/scalar"
diff -u tests/vectors/scalar.txt "$tmp/scalar"
lean -DwarningAsError=true --root=lean -o "$tmp/Wire.olean" --run lean/Wire.lean > "$tmp/wire"
lean -DwarningAsError=true --root=lean -o "$tmp/Envelope.olean" lean/Envelope.lean
lean -DwarningAsError=true --root=lean -o "$tmp/FastpBackend.olean" lean/FastpBackend.lean
if [ "$draft" = v4 ]; then
    lean -DwarningAsError=true --root=lean -o "$tmp/Fastp.olean" lean/Fastp.lean
    lean -DwarningAsError=true --root=lean -o "$tmp/FastpWallet.olean" lean/FastpWallet.lean
    lean -DwarningAsError=true --root=lean -o "$tmp/FastpSigning.olean" lean/FastpSigning.lean
    lean -DwarningAsError=true lean/FastpProtocols.lean
fi
lean -DwarningAsError=true lean/Nonces.lean
if [ "$draft" != v4 ]; then
    lean -DwarningAsError=true lean/Final.lean
fi
diff -u tests/vectors/wire.txt "$tmp/wire"
# Check the full protocol model (including verification and failure paths)
# and the independent success-only packed arithmetic model.
for name in shake256 session preprocess tweaked adaptor hd; do
    for model in Vectors PackedVectors; do
        lean -DwarningAsError=true --run "$ref/lean/$model.lean" "$name" > "$tmp/$name"
        cmp "$tmp/$name" "$ref/testdata/$expanded/$name.txt"
        if [ "$draft" != v4 ] && [ "$name" != hd ]; then
            lean -DwarningAsError=true --run "$ref/lean/$model.lean" "$name" --compact > "$tmp/$name"
            cmp "$tmp/$name" "$ref/testdata/$final/$name.txt"
        fi
    done
    if [ "$name" = shake256 ]; then
        # The remaining rows use a short message outside the Go session API.
        head -n 6 "$tmp/$name" | diff -u "$fixtures/shake256.txt" -
    else
        cmp "$tmp/$name" "$fixtures/$name.txt"
    fi
done
