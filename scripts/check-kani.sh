#!/bin/sh
# Run Kani formal verification proofs on the exact production scalar_bytes.rs
# and wire.rs codecs plus bridge.rs signed-digit comb identities.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/secp521r1-kani.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT

mkdir -p "$tmp/verify" "$tmp/src" "$tmp/fastp/src"
cp verify/proofs.rs "$tmp/verify/"
cp src/scalar_bytes.rs src/wire.rs "$tmp/src/"

cat > "$tmp/fastp/Cargo.toml" <<'EOF'
[package]
name = "fastp"
version = "0.1.0"
edition = "2024"
EOF

cat > "$tmp/fastp/src/lib.rs" <<'EOF'
pub struct Secret<const N: usize>(pub [u8; N]);
impl<const N: usize> Secret<N> {
    pub const fn zero() -> Self {
        Self([0; N])
    }
}
EOF

cat > "$tmp/Cargo.toml" <<'EOF'
[package]
name = "secp521r1-kani"
version = "0.1.0"
edition = "2024"

[lib]
path = "verify/proofs.rs"

[features]
hd = []
musig2 = []

[dependencies]
fastp = { path = "fastp" }

[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ['cfg(secp521r1_ct)', 'cfg(kani)'] }
EOF

cd "$tmp"
if [ "${1:-}" = "--check-only" ]; then
    cargo check --features hd
else
    cargo kani --lib --features hd --default-unwind 150 --output-format terse
fi
