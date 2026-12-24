# Security

Use disposable test data only. [Report a suspected vulnerability privately](https://github.com/darioAnongba/libp521-rs/security/advisories/new)
through GitHub. Include the revision, affected invariant and a synthetic
reproducer. Keep private keys and real wallet data out of reports.

- Bind the selected draft out of band. Authenticate participants, roster
  order, message and aggregate key before sharing nonces.
- Never fork, snapshot or restore a live signing session. Rust ownership
  prevents ordinary reuse within one process. It cannot prevent rollback.
- Generate an independent adaptor secret. Publishing a completed signature
  alongside a pre-signature reveals that secret by design.
- Use batch verification only for public inputs. It uses variable-time
  arithmetic and can accept an invalid batch with small probability.
- Protect extended public keys. Together with a normal child secret they
  allow recovery of the parent secret. Private envelopes contain plaintext
  key material. Check the expected parent key independently of the four-byte
  fingerprint. Hardened derivation always requires a private key.
- Keep key type, hybridization and profile negotiation outside the packed
  key. Store the draft with a seed. Signatures in drafts 5 and 6 have equal
  lengths and distinct domains. Signature arrays alone cannot enforce this.
  Never auto-detect a profile or retry a different one on failure.
- Selected buffers use zeroization. Copies, compiler temporaries, timing
  behavior and fault resistance have not been audited.

## Standalone fastp experiment

The [draft 4 adapter](interop/fastp/README.md) has a separate implementation
of signing, private HD derivation, MuSig2 and adaptor signatures.
Keep inputs synthetic. Its secret
scalars use the backend's fixed-base operation, including the unreleased
response in the signing self-check. The variable-time half of that check
uses public points and the challenge. Public keys, commitments, messages,
indices, lengths and final validity predicates are observable. The caller
provides auxiliary randomness. Signing returns no bytes on a failed check.

MuSig2 requires a caller-supplied cryptographic RNG implementing
`rand_core::TryCryptoRng`. Supply 32 fresh, secret bytes per reservation.
RNG failure aborts the attempt. Never reuse entropy, clone RNG state or
restore a snapshot with a live nonce. A claim or signature attempt consumes
its handle even on failure. Rust ownership cannot prevent process forks
or rollback. Authenticate the roster, aggregate key, tweaks and message.
Roster order, public nonce pairs, tweaks and adaptor points are public.
Use a dedicated adaptor secret. Anyone with the pre-signature and its
completion can recover that secret.

The adapter uses fastp's `Secret` wrapper for selected buffers and clears
selected arithmetic words. Input buffers, moved values, SHAKE state,
intermediate points and compiler temporaries can retain data. The portable
build and the emulator checks imply no timing guarantees on embedded CPUs.
The new bridge uses pinned backend internals outside the upstream proofs.

## Secret-dependent control flow

The [wallet backend](src/backend.rs) uses the [vendored fastp pin](vendor/fastp/README.md)
on drafts 4, 5 and 6. Use optimized release builds. Debug builds and overflow
checks can expose secret-dependent behavior. An embedding workspace controls
its own Cargo profiles. See the [upstream build notes](vendor/fastp/rust/src/lib.rs)
for optimization, fat LTO and reserved AArch64 register constraints.
Enable `fixed-x18` when the build reserves x18 explicitly.

Initialization retains about 384 KiB of curve tables for the life of the
process. Each thread has its own fastp scratch space. Each prepared verifier
caches 740 public words for one key. A roster tweak replaces that verifier.
No global cache grows with the number of keys.

Fixed-base multiplication handles secret keys, nonces, watch-only HD offsets
and unreleased responses. A watch-only offset point is the difference between
two public keys. Its zero case is observable. Public point additions and
products with public coefficients may take variable time. Messages, lengths,
challenges, public points, roster order, indices, tweaks, commitments, final
validity bits and errors are observable. Self-checks keep responses private
through the equation comparison. The randomized batch API accepts public
inputs only.

Selected key and nonce buffers use fastp's `Secret` wrapper. Arithmetic
copies, thread-local storage, tiny-keccak SHAKE state, compiler temporaries
and caller buffers can retain sensitive bytes. The new bridge and prepared
table layout depend on pinned internals. Upstream proofs do not cover them.

Run `scripts/check-ct.sh` on Linux with Valgrind, its headers and a C compiler.
CI runs the portable wallet (`--no-default-features`) on x86-64 and ARM64
in release mode with and without ThinLTO. This check does not exercise the
default assembly. The test-only driver first requires Memcheck to catch both an intentional
secret-dependent branch and a secret-indexed memory read.
It marks synthetic secret key bytes, seeds, auxiliary data, adaptor secrets
and fresh nonce entropy undefined, and exercises optimized signing, HD,
adaptor and MuSig2 code for all three drafts. The instrumented build
marks public keys, commitments, challenge coefficients and final predicate
bits defined. It keeps responses marked through self-verification. No suppressions are installed.

The driver inspects Memcheck's shadow bits to confirm that private scalar
payloads, chain codes, partial responses and final responses still carry
marks. In a compact header only bit 1 must stay marked through the
self-check. Every other header bit and the public point must be defined.
It exercises auxiliary randomness, adaptor secrets and MuSig2 entropy
with unmarked signing keys so a marked key cannot mask a missing annotation.
With a fixed unmarked key and adaptor point, the driver marks just the first
or last auxiliary byte and checks the response of both signing paths.
It also exercises self-verification's parser and equation with a marked
response of zero, the group order minus one and the group order. Only
the last input must fail scalar parsing. The first two fail the equation
for the selected synthetic signature. Both the direct and prepared verifiers
check these boundaries. The driver marks message bytes through hashing,
releases the public challenge and keeps responses marked during prepared
Schnorr, adaptor and aggregate self-checks.

For private HD envelopes the driver marks the 64-byte chain code and
66-byte scalar independently, together and neither. It checks the shadow
of the header, chain and key after import, private and public export, and
normal and hardened derivation. With just the scalar marked, only the
hardened chain code should carry marks after the parent point is released.
The driver also exercises wrong-kind and zero-scalar rejection.

These checks measure whether the test tracks the inputs. They do not
establish how much entropy an output contains.

### RustCrypto reference controls

The rest of the driver exercises arithmetic from the development-only
reference. These controls give no coverage of fastp arithmetic.

The [scalar proofs](lean/README.md#rust-implementation-checks) use portable
conditional moves for some checks. The native driver exercises equality
and conditional selection with both predicate outcomes marked, revealing
only the final synthetic predicate for comparison.

The driver checks [Montgomery conversion](lean/README.md#montgomery-conversion)
in each direction. It marks one of the 66 input bytes at a time on import,
then starts from clean residues and marks one of the nine words at a time
on export. The cases include zero, one, the inverse of the Montgomery radix
and the order minus one. They exercise both outcomes of the final subtraction.
Only the validity and equality bits are released. The equality bit must
still carry a mark before release.

The product checks mark each of the nine stored words in turn. They test
both operand positions against tripling by addition and compare squaring
to an unmarked product. Both signs of one exercise the two final correction
outcomes. Each comparison must retain a mark until its result is released.

The [inversion checks](lean/README.md#scalar-inversion) exercise the
fixed-schedule scalar `invert` path on zero, ±1 and ±3. Both inversion
and product checks also use raw residues of the form `3 × 2^r`. They
include 61, 62 and 63 initial even steps and a run of 519. The driver
marks one stored word per run. It requires a marked rejection bit for zero.
For nonzero inputs it keeps the inverse private through multiplication by
the original unmarked input and comparison with one. This covers scalar
inversion only. Coordinate field inversion uses a different modulus.

The wide arithmetic checks feed a marked word directly to the
nine-by-one multiplication at the two batch widths. Both the low
product and the high carry must still affect their comparisons. A
separate subtraction sends a borrow through all nine low words into
the high word. Both possible borrow outcomes are checked. Only the
final equality bits are released. These checks use the original
backend without the callbacks or substitutions used for verification.

For fixed-base multiplication, the driver marks a single byte and exercises
all signed radix-16 digits near each end of the scalar, a carry chain into
the top byte, zero and bit 520. The result must retain marks through the
equality check against an independently computed variable-base product.
Only that final comparison bit is released.

This tests data-dependent branches and addresses in executed paths for the
tested compilers and targets. It cannot certify constant-time behavior, rule out
operand-dependent instruction latency, model all microarchitectural effects
or cover a production binary whose optimization differs. Recheck after
changes to arithmetic, compiler, features or target. The C shim and Rust
FFI are compiled separately for this check only.
