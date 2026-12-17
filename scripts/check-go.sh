#!/bin/sh
# Run the pinned Go tests and a mixed Rust/Go signing exchange.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
ref=$(cd "${1:?pass a libp521 checkout}" && pwd)
test "$(git -C "$ref" rev-parse HEAD)" = 848ce8e45789d1e3e310203b5d0944752354abce
test -z "$(git -C "$ref" status --porcelain --untracked-files=all)"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-go.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cd "$ref"
export GOWORK=off
go test -count=1 ./...
go test -run='^$' -bench=. -benchtime=1x "$root/interop/peer.go" "$root/interop/bench_test.go"
go build -o "$tmp/peer" "$root/interop/peer.go"
cd "$root"
P521_REFERENCE="$ref" P521_GO_PEER="$tmp/peer" cargo test --release --locked --test go -- --ignored
