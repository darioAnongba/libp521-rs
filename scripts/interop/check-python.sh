#!/bin/sh
# Cross-verify secp521r1 against BitcoinWaystone/bips PR #3 reference.py (32ad551193).
set -eu
script_dir=$(cd "$(dirname "$0")" && pwd)
ref_sha="32ad551193791e36c4aad572d3f42951129798d9"
ref_url="https://raw.githubusercontent.com/BitcoinWaystone/bips/${ref_sha}/bip-schnorr-secp521r1/reference.py"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/secp521r1-py-interop.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT

if [ "${1:-}" != "" ]; then
    ref_py="$1"
else
    ref_py="$tmp/reference.py"
    curl -fsSL "$ref_url" -o "$ref_py"
fi

driver=$("$script_dir/build-driver.sh" "$tmp")
python3 "$script_dir/check_python.py" "$driver" "$ref_py"
