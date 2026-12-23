// C references for the comparison executable only. All keys are synthetic.
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>
#include <secp521r1.h>
#include <secp521r1_schnorrsig.h>

int create_bip340(const unsigned char *sk, const unsigned char *msg,
                  unsigned char *pk, unsigned char *sig) {
    secp256k1_context *ctx = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
    secp256k1_keypair kp;
    secp256k1_xonly_pubkey key;
    int ok = secp256k1_keypair_create(ctx, &kp, sk)
        && secp256k1_keypair_xonly_pub(ctx, &key, NULL, &kp)
        && secp256k1_xonly_pubkey_serialize(ctx, pk, &key)
        && secp256k1_schnorrsig_sign32(ctx, sig, msg, &kp, NULL);
    secp256k1_context_destroy(ctx);
    return ok;
}

int verify_bip340(const unsigned char *pk, const unsigned char *msg,
                  const unsigned char *sig) {
    secp256k1_xonly_pubkey key;
    return secp256k1_xonly_pubkey_parse(secp256k1_context_static, &key, pk)
        && secp256k1_schnorrsig_verify(secp256k1_context_static, sig, msg, 32, &key);
}

int verify_p521(const unsigned char *pk, const unsigned char *msg,
                const unsigned char *sig) {
    secp521r1_pubkey key;
    return secp521r1_ec_pubkey_parse(secp521r1_context_static, &key, pk, 66)
        && secp521r1_schnorrsig_verify(secp521r1_context_static, sig, msg, 32, &key);
}
