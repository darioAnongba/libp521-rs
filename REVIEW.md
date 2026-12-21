# Packed P-521 compatibility review

Compare each Rust module to its [pinned Go and Lean revision](README.md#choose-a-draft).
The [profile history](https://github.com/Roasbeef/libp521/blob/a19d6d29309f57b46885c9ead8d6605faef9c403/docs/wiki/specs/packed.md#profile-history)
distinguishes the three wallet domains. The root API stays on draft 4.
Use synthetic keys only.

## Findings and changes

| Area | Finding and resolution | Evidence |
| --- | --- | --- |
| Key handling | Added OS key generation and explicit 67-byte compressed SEC1 conversions. Validate the full point and compare its canonical Y parity after decoding. The all-zero packed point is finite. | [Key code](src/protocol.rs), [parser comparison](tests/go.rs) |
| Transcript | Reduce all 528 bits in drafts 4 and 5. Mask before reduction in draft 6. Reject noncanonical external scalars in every draft. Check domain separation even after repacking. | [Transcript](src/transcript.rs), [wire proofs](lean/Wire.lean) |
| HD keys | Added typed private and public 146-byte envelopes, parent fingerprints, root checks and depth overflow rejection. Upstream specifies the envelope in Lean. Its Go package exposes derivation without this codec. | [HD tests](tests/support/hd.rs), [header proofs](verify/wire.rs) |
| Schnorr and batching | Verify the exact final wire encoding before release. Parse every batch row before sampling. Reject zero and out-of-range random coefficients. A singleton uses ordinary verification. Only multi-row public batches use variable-time arithmetic. | [Signing](src/protocol.rs), [batch code](src/batch.rs) |
| MuSig2 | Added packed-byte sorting, ordered key access and individual share verification. Check every share again at combination. Test all nine combinations of the three nonce modes with a live Go signer, including rounds with additive tweaks. | [Sessions](src/musig2.rs), [Go peer](interop/peer.go), [negative cases](tests/interop.rs) |
| Adaptors | Compare the derived secret point in projective coordinates with constant-time equality. Reject a mismatched secret, changed commitment or zero underlying nonce. Verify the pre-signature and completion. | [Adaptor code](src/adaptor.rs), [tests](tests/support/adaptor.rs) |
| Secret handling | Combined zero and range validation into one validity decision. Keep key storage, auxiliary masks and nonce material in zeroizing wrappers. Test optimized code with marked secrets, including unreleased responses during self-checks. | [Security boundaries](SECURITY.md), [test driver](scripts/ct/run.rs) |
| Performance | Cache each public key on first use. Offer a per-key table for repeated Schnorr equations. Retain full-width responses and share checks. Use the shorter challenge schedule only on drafts 5 and 6. | [Benchmarks](BENCHMARKS.md), [generator](lean/Generator.lean), [challenge tables](lean/Verifier.lean) |

## Decisions from the Delving discussion

[Sipa's reply](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723/4)
suggests several independent changes. Some require a new profile.

| Topic | Decision |
| --- | --- |
| Point signs and type information | Preserve Y parity. Keep the other six reserved bits zero in packed keys and nonce points. Negotiate hybridization separately. |
| Expansion | Use one length-framed, domain-separated SHAKE256 construction across protocols. Retain the draft's 66-byte auxiliary mask. |
| Draw width | Drafts 4 and 5 reduce all 528 bits. Draft 6 adopts the 521-bit mask for HD splits, nonces, MuSig2 weights and binding factors. Fresh key and batch samples still reject invalid values after masking. |
| Challenge | Draft 4 retains the full scalar. Drafts 5 and 6 frame a separate 32-byte request. A longer request followed by truncation would yield a different challenge. |
| Signature size | The [compact layout](src/wire.rs) is optional in draft 4 and mandatory for final signatures in drafts 5 and 6. Bit 1 carries response bit 520. Restore the original packed point before hashing. |

[Reply 13 by aphanley](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723/13)
asks about threshold-compatible hardened derivation. All three drafts hash
the private parent for a hardened step. None specifies a threshold PRF.
Do not reconstruct a group secret to use this API. A distributed derivation
protocol would need a specification, participant and failure rules, security
analysis and independent test vectors.

## SHRINCSnet

The [proposed tapscript verifier](https://github.com/shrincsnet/bitcoin-dev/blob/dce96a5918a795d4e46e14d90bab58685b46ff9e/src/test/p521_tests.cpp)
in PR #120 uses packed draft 4. [Rust tests](tests/shrincsnet.rs) check all
19 Schnorr cases and reproduce the first signature. All 34 valid signatures
from the separate x-only suite must fail under draft 4. The fixture files
and their MIT notice come from that commit.

The [transaction replay](tests/tapscript.rs) independently reconstructs
Taproot and P2MR commitments and the signature messages from all 49
[script fixtures](tests/vectors/shrincsnet/p521_tapscript_vectors.json).
It checks 23 accepts and 26 rejects, including the two cases with P-521
disabled, annexes, code separators, explicit hash types, mixed keys and
validation weight. It supports only the operations and encodings in that
corpus. Unknown instructions panic even in a negative case. The comparison
covers acceptance, without matching a particular node error string.

## Remaining boundaries

- Rust callers submit complete ordered nonce and share slices. Go also
  supports incremental registration. Rust draws fresh session randomness
  from the OS and exposes checked adaptor completion only. The test peer
  exercises wire compatibility across these API differences.
- RustCrypto supplies field, scalar and group operations. Upstream's Go
  implementation proofs cannot establish Rust correctness. The [proof
  map](lean/README.md) separates Lean models, direct Rust checks and tests.
  An end-to-end refinement proof would need to connect RustCrypto and
  the compiled code to the models. The upstream [proof status](https://github.com/Roasbeef/libp521/blob/a19d6d29309f57b46885c9ead8d6605faef9c403/docs/wiki/open-questions.md)
  also tracks protocol security questions.
- The Linux secret-flow check covers executed branches and memory accesses.
  Compiler output, other targets, instruction latency, fault resistance and
  complete secret erasure still need independent review.
- No Bitcoin consensus rules, descriptors, PSBT integration or deployed
  wallet address format are defined here. The provisional HD envelope
  has no checksum or authentication.
