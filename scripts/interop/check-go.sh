#!/bin/sh
# Bidirectional cross-verification between secp521r1 (Rust) and
# Roasbeef/libp521 (Go reference at 47c384f558) across core Schnorr and
# opt-in experimental adaptor, HD, and MuSig2 protocols.
set -eu
script_dir=$(cd "$(dirname "$0")" && pwd)
go_repo_url="https://github.com/Roasbeef/libp521.git"
go_sha="47c384f55873fecb2a3d7465b7fdfad188acca7f"

tmp=$(mktemp -d "${TMPDIR:-/tmp}/secp521r1-go-interop.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT

if [ "${1:-}" != "" ]; then
    go_dir="$1"
else
    go_dir="$tmp/libp521"
    git init -q "$go_dir"
    git -C "$go_dir" fetch -q --depth 1 "$go_repo_url" "$go_sha"
    git -C "$go_dir" checkout -q FETCH_HEAD
fi

driver=$("$script_dir/build-driver.sh" "$tmp")
mkdir -p "$go_dir/cmd/rustinterop"
cp "$script_dir/go_harness.go" "$go_dir/cmd/rustinterop/main.go"
(cd "$go_dir" && go run ./cmd/rustinterop "$driver")
rm -rf "$go_dir/cmd/rustinterop"
