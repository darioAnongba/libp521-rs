#!/bin/sh
# Build the two binaries from the pinned bitcoin-dev tree first.
set -eu
cd "$(dirname "$0")/.."
node=$(cd "${1:?pass a bitcoin-dev checkout}" && pwd)
bin=$(cd "${2:?pass its build/bin directory}" && pwd)
pin=dce96a5918a795d4e46e14d90bab58685b46ff9e
if [ "$(git -C "$node" rev-parse HEAD)" != "$pin" ] || ! git -C "$node" diff --quiet HEAD --; then
    echo "Expected clean shrincsnet/bitcoin-dev #120 at $pin" >&2
    exit 1
fi
for file in tests/vectors/shrincsnet/*.json; do
    cmp "$file" "$node/src/test/data/${file##*/}"
done

# Keep P2P off and use a fresh RPC cookie, port and data directory for each run.
P521_CLI="$bin/bitcoin-cli"
P521_PORT=$(python3 -c 'import socket
with socket.socket() as s:
    s.bind(("127.0.0.1", 0))
    print(s.getsockname()[1])')
P521_DATA=$(mktemp -d "${TMPDIR:-/tmp}/p521-node.XXXXXXXX")
export P521_CLI P521_PORT P521_DATA
export PYTHONPATH="$node/test/functional"
export PYTHONDONTWRITEBYTECODE=1
"$bin/bitcoind" -regtest -datadir="$P521_DATA" -rpcport="$P521_PORT" \
    -networkactive=0 -listen=0 -dnsseed=0 -discover=0 -acceptnonstdtxn=0 \
    -testactivationheight=p2mr@1 -testactivationheight=hashcover@1 \
    -testactivationheight=p521@105 -printtoconsole=0 &
pid=$!
cleanup() {
    kill "$pid" 2>/dev/null || :
    wait "$pid" || :
    rm -rf "$P521_DATA"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
"$P521_CLI" -regtest -datadir="$P521_DATA" -rpcport="$P521_PORT" \
    -rpcwait -rpcwaittimeout=30 getblockcount
cargo test --locked --release --test tapscript -- --ignored --nocapture
