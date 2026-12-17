# Security

Use disposable test data only. Report suspected vulnerabilities privately
to the maintainer through GitHub private vulnerability reporting when
available. Include the revision, affected invariant and a synthetic
reproducer. Keep private keys and real wallet data out of reports.

- Bind draft 4 out of band. Authenticate participants, roster order, message
  and aggregate key before sharing nonces.
- Never fork, snapshot or restore a live signing session. Rust ownership
  prevents ordinary reuse within one process. It cannot prevent rollback.
- Protect extended public keys. Together with a normal child secret they
  allow recovery of the parent secret.
- Selected buffers use zeroization. Copies, compiler temporaries, timing
  behavior and fault resistance have not been audited.
