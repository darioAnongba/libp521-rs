"""Stateless test co-signer from the pinned node's functional test suite."""

import hashlib
import sys

from test_framework.crypto.shrincs import shrincs_keygen, shrincs_sign

secret, public = shrincs_keygen(hashlib.sha384(b"regtest fallback").digest(), bytes([0, 4]))
if len(sys.argv) == 1:
    print(public.hex())
else:
    digest = bytes.fromhex(sys.argv[1])
    print(shrincs_sign(digest, b"bitcoin/tapscript", secret, None, None).hex())
