# Security

Use disposable test data only. [Report a suspected vulnerability privately](https://github.com/darioAnongba/libp521-rs/security/advisories/new)
through GitHub. Include the revision, affected invariant and a synthetic
reproducer. Keep private keys and real wallet data out of reports.

- Bind draft 4 out of band. Authenticate participants, roster order, message
  and aggregate key before sharing nonces.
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
  key. Never auto-detect a profile or fall back to the compact transport.
- Selected buffers use zeroization. Copies, compiler temporaries, timing
  behavior and fault resistance have not been audited.

## Secret-dependent control flow

Signing, private derivation and adaptor completion use the regular RustCrypto
group operations. Only public batch verification opts into variable-time
multiscalar multiplication. Treat message lengths, derivation indices,
roster membership and order, public keys and commitments as public.
Secret parsing combines range and nonzero checks before its validity exit.
Zero nonces, infinity and failed self-checks are observable errors.
Fixed-base multiplication uses RustCrypto's precomputed generator tables.
The table scan selects entries conditionally. Its [Lean model](lean/Generator.lean)
assumes constant-time selection and correct table initialization.

Run `scripts/check-ct.sh` on Linux with Valgrind, its headers and a C compiler.
The test-only driver first requires Memcheck to catch both an intentional
secret-dependent branch and a secret-indexed memory read.
It marks synthetic secret key bytes, seeds, auxiliary data, adaptor secrets
and fresh nonce entropy undefined, and exercises optimized signing, HD,
adaptor and MuSig2 code. The instrumented build marks normalized public keys,
public commitments and final predicate bits defined. It keeps responses
marked through self-verification. No suppressions are installed.

This tests data-dependent branches and addresses in executed paths for one
compiler and target. It cannot certify constant-time behavior, rule out
operand-dependent instruction latency, model all microarchitectural effects
or cover a production binary whose optimization differs. Recheck after
changes to arithmetic, compiler, features or target. The C shim and Rust
FFI are compiled separately for this check only.
