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
  allow recovery of the parent secret.
- Selected buffers use zeroization. Copies, compiler temporaries, timing
  behavior and fault resistance have not been audited.
