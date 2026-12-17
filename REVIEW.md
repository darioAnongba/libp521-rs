# Draft 4 compatibility review

This review compares the Rust wallet API with [Roasbeef/libp521 at
848ce8e](https://github.com/Roasbeef/libp521/tree/848ce8e45789d1e3e310203b5d0944752354abce)
and its [packed specification](https://github.com/Roasbeef/libp521/blob/848ce8e45789d1e3e310203b5d0944752354abce/docs/wiki/specs/packed.md).
The target is byte agreement on draft 4 and interoperability between
independent signers. Use synthetic keys only.

## Findings and changes

| Area | Finding and resolution | Evidence |
| --- | --- | --- |
| Key handling | Added OS key generation and explicit 67-byte compressed SEC1 conversions. Validate the full point and compare its canonical Y parity after decoding. The all-zero packed point is finite. | [Key code](src/lib.rs), [parser comparison](tests/go.rs) |
| Transcript | The high seven bits of a 66-byte hash input to the reducer matter. Split off the high byte before reduction. Keep externally received scalars strict. The live suite now rejects all three earlier drafts, even when the old point and scalar parse. | [Transcript](src/transcript.rs), [wire proofs](lean/Wire.lean) |
| HD keys | Added typed private and public 146-byte envelopes, parent fingerprints, root checks and depth overflow rejection. Upstream specifies the envelope in Lean. Its Go package exposes derivation without this codec. | [HD tests](tests/hd.rs), [header proofs](verify/wire.rs) |
| Schnorr and batching | Keep the 132-byte signature and verify before release. Parse every batch row before sampling. Reject zero and out-of-range random coefficients. A singleton uses ordinary verification. Only multi-row public batches use variable-time arithmetic. | [Signing](src/lib.rs), [batch code](src/batch.rs) |
| MuSig2 | Added packed-byte sorting, ordered key access and individual share verification. Check every share again at combination. Test all nine combinations of the three nonce modes with a live Go signer, including rounds with additive tweaks. | [Sessions](src/musig2.rs), [Go peer](interop/peer.go), [negative cases](tests/interop.rs) |
| Adaptors | Compare the derived secret point in projective coordinates with constant-time equality. Reject a mismatched secret, changed commitment or zero underlying nonce. Verify the pre-signature and completion. | [Adaptor code](src/adaptor.rs), [tests](tests/adaptor.rs) |
| Secret handling | Combined zero and range validation into one validity decision. Keep key storage, auxiliary masks and nonce material in zeroizing wrappers. Test optimized code with marked secrets, including unreleased responses during self-checks. | [Security boundaries](SECURITY.md), [test driver](scripts/ct/run.rs) |
| Performance | Use RustCrypto's fixed-base table, joint multiplication in share checks and the known unit weight of the second participant. Keep signing self-checks and full challenges. | [Benchmarks](BENCHMARKS.md), [table model](lean/Generator.lean) |

## Decisions from the Delving discussion

[Sipa's reply](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723/4)
suggests several independent changes. Some require a new profile.

| Topic | Decision |
| --- | --- |
| Point signs and type information | Preserve Y parity. Keep the other six reserved bits zero in packed keys and nonce points. Negotiate hybridization separately. |
| Expansion | Use one length-framed, domain-separated SHAKE256 construction across protocols. Retain the draft's 66-byte auxiliary mask. |
| Draw width | Sipa suggests 521 bits. For transcript draws, draft 4 reduces all 528 bits once with no retry loop. Masking the top seven bits here would change wallets and signatures. Fresh key generation and batch coefficients use a different rule and mask to 521 bits. |
| Challenge | Retain the full scalar challenge. A 256-bit challenge changes the verifier and needs its own analysis, version and vectors. |
| Signature size | Offer an explicit [131-byte transport](src/compact.rs) for completed signatures. The layout is local. Bit 1 in the first transport byte carries response bit 520. Restore the exact 132-byte signature before verification. The transport never changes the challenge input. |

[Reply 13 by aphanley](https://delvingbitcoin.org/t/exploring-p-521-for-bitcoin-bip-32-schnorr-and-musig2/3723/13)
asks about threshold-compatible hardened derivation. Draft 4 hashes the
private parent for a hardened step. There is no threshold PRF in this
profile. Do not reconstruct a group secret to use this API. A distributed
derivation protocol would need a specification, participant and failure
rules, security analysis and independent test vectors.

## Remaining boundaries

- Rust callers submit complete ordered nonce and share slices. Go also
  supports incremental registration. Rust draws fresh session randomness
  from the OS and exposes checked adaptor completion only. The test peer
  exercises wire compatibility across these API differences.
- RustCrypto supplies field, scalar and group operations. Upstream's Go
  implementation proofs cannot establish Rust correctness. The [proof
  map](lean/README.md) separates Lean models, direct Rust checks and tests.
  An end-to-end refinement proof would need to connect RustCrypto and
  the compiled code to the models. The upstream [proof status](https://github.com/Roasbeef/libp521/blob/848ce8e45789d1e3e310203b5d0944752354abce/docs/wiki/open-questions.md)
  also tracks protocol security questions.
- The Linux secret-flow check covers executed branches and memory accesses.
  Compiler output, other targets, instruction latency, fault resistance and
  complete secret erasure still need independent review.
- No Bitcoin consensus rules, descriptors, PSBT integration or deployed
  wallet address format are defined here. The provisional HD envelope
  has no checksum or authentication. The compact transport has no upstream
  interoperability claim.
