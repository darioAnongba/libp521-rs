#!/bin/sh
# Run standalone Kani on the exact byte routines, without a curve stub.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/p521-wire.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/verify" "$tmp/src"
cp verify/wire.rs "$tmp/verify/"
cp src/wire.rs "$tmp/src/"
cd "$tmp"
kani --default-unwind 150 verify/wire.rs
