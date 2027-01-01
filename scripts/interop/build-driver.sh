#!/bin/sh
# Build scripts/interop/driver.rs in a temporary manifest without mutating
# Cargo.toml or Cargo.lock, and print the built binary path.
set -eu
repo_root=$(cd "$(dirname "$0")/../.." && pwd)
out_dir=${1:?usage: build-driver.sh <temp-dir>}

cp "$repo_root/Cargo.toml" "$repo_root/Cargo.lock" "$repo_root/README.md" "$out_dir/"
cp -R "$repo_root/src" "$repo_root/vendor" "$repo_root/benches" "$out_dir/"
cp "$repo_root/scripts/interop/driver.rs" "$out_dir/interop_driver.rs"

cat >> "$out_dir/Cargo.toml" <<'EOF'

[[bin]]
name = "interop-driver"
path = "interop_driver.rs"
EOF

target_dir="${CARGO_TARGET_DIR:-$out_dir/target}"
CARGO_TARGET_DIR="$target_dir" cargo build \
    --manifest-path "$out_dir/Cargo.toml" \
    --locked --release --all-features --bin interop-driver >&2

printf '%s\n' "$target_dir/release/interop-driver"
