#!/bin/sh
# Run the pinned Go tests and a mixed Rust/Go signing exchange.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
ref=$(cd "${1:?pass a libp521 checkout}" && pwd)
. "$root/scripts/profile.sh"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-go.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
cd "$ref"
export GOWORK=off
go test -count=1 ./...
go test -run='^$' -bench=. -benchtime=1x "$root/interop/peer.go" "$root/interop/bench_test.go"
go build -o "$tmp/peer" "$root/interop/peer.go"
cd "$root"
P521_REFERENCE="$ref" P521_GO_PEER="$tmp/peer" cargo test --release --locked --test go -- --ignored "$draft::"
