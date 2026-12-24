# fastp source pin

Source is [Anthropic note 000002](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000002-fast-p521-p384/code/small)
at `a9d52cd52f439085d5bcb306a8c318cd258878e9` under [MIT](LICENSE-MIT).

The library needs `rust/src` and `asm` with the AArch64 assembly joined
by the pinned `parts/join.sh`. Cargo uses a library-only manifest to
avoid fetching sources, running a generator or requiring a checkout of
the notes at build time. The only edit to upstream Rust is two includes
at the end of `public.rs` for our bridges in `interop/fastp`.

Run `python3 -B scripts/compare-fastp.py /path/to/crypto-notes --standalone /new/path`
from the project root to check the tree against a fresh export of the
pinned commit. Upstream proof claims do not extend to the bridges.
