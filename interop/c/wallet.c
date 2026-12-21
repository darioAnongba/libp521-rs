/* Single-threaded Criterion fixture. All keys are synthetic. */
#include <stdint.h>
#include <string.h>
#include "secp521r1.h"
#include "secp521r1_extrakeys.h"
#include "secp521r1_hd.h"
#include "secp521r1_musig.h"
#include "secp521r1_schnorrsig.h"

#define CHECK(call) do { if (!(call)) return 0; } while (0)

static secp521r1_context *ctx;
static secp521r1_hd_xpriv root;
static secp521r1_hd_xpub watch;
static secp521r1_pubkey keys[2], aggregate, adaptor;
static secp521r1_keypair signers[2];
static secp521r1_musig_keyagg_cache roster;
static unsigned char secrets[2][66], msg[32];
static const unsigned char aux[32] = {0};

int wallet_setup(void) {
    unsigned char seed[32], t[66];
    secp521r1_hd_xpriv child;
    const secp521r1_pubkey *members[] = {&keys[0], &keys[1]};
    int i;
    memset(seed, 42, sizeof(seed));
    memset(msg, 7, sizeof(msg));
    memset(t, 1, sizeof(t));
    ctx = secp521r1_context_create(SECP521R1_CONTEXT_NONE);
    CHECK(ctx != NULL);
    CHECK(secp521r1_hd_master(ctx, &root, seed, sizeof(seed)));
    CHECK(secp521r1_hd_xpub_from_xpriv(ctx, &watch, &root));
    CHECK(secp521r1_hd_derive_priv(ctx, &child, &root, 1));
    CHECK(secp521r1_hd_xpriv_seckey(ctx, secrets[0], &root));
    CHECK(secp521r1_hd_xpriv_seckey(ctx, secrets[1], &child));
    for (i = 0; i < 2; i++) {
        CHECK(secp521r1_keypair_create(ctx, &signers[i], secrets[i]));
        CHECK(secp521r1_keypair_pub(ctx, &keys[i], &signers[i]));
    }
    CHECK(secp521r1_ec_pubkey_create(ctx, &adaptor, t));
    return secp521r1_musig_pubkey_agg(ctx, &aggregate, &roster, members, 2);
}

void wallet_close(void) {
    secp521r1_context_destroy(ctx);
}

int wallet_sign(unsigned char out[132]) {
    return secp521r1_schnorrsig_sign(ctx, out, msg, sizeof(msg), &signers[0], aux);
}

int wallet_verify(const unsigned char sig[132], int joint) {
    return secp521r1_schnorrsig_verify(ctx, sig, msg, sizeof(msg), joint ? &aggregate : &keys[0]);
}

int wallet_presign(unsigned char out[132]) {
    return secp521r1_adaptor_presign(ctx, out, msg, sizeof(msg), &signers[0], &adaptor, aux);
}

int wallet_private(unsigned char out[146], uint32_t index) {
    secp521r1_hd_xpriv child;
    CHECK(secp521r1_hd_derive_priv(ctx, &child, &root, index));
    return secp521r1_hd_xpriv_serialize(ctx, out, &child);
}

int wallet_public(unsigned char out[146], uint32_t index) {
    secp521r1_hd_xpub child;
    CHECK(secp521r1_hd_derive_pub(ctx, &child, &watch, index));
    return secp521r1_hd_xpub_serialize(ctx, out, &child);
}

/* An xpriv contains only the serialized private node. Copying the root
 * starts a fresh walk with no cached point or fingerprint. */
int wallet_path(unsigned char out[][146], const uint32_t *indices, size_t count) {
    secp521r1_hd_xpriv parent = root, child;
    size_t i;
    for (i = 0; i < count; i++) {
        CHECK(secp521r1_hd_derive_priv(ctx, &child, &parent, indices[i]));
        CHECK(secp521r1_hd_xpriv_serialize(ctx, out[i], &child));
        parent = child;
    }
    return 1;
}

int wallet_siblings(unsigned char out[][146], uint32_t count) {
    secp521r1_hd_xpriv child;
    secp521r1_hd_xpub public_child;
    uint32_t i;
    for (i = 0; i < count; i++) {
        CHECK(secp521r1_hd_derive_priv(ctx, &child, &root, i));
        CHECK(secp521r1_hd_xpub_from_xpriv(ctx, &public_child, &child));
        CHECK(secp521r1_hd_xpub_serialize(ctx, out[i], &public_child));
    }
    return 1;
}

/* Each signer and the combiner process the same two serialized pairs
 * independently, as they do in the Rust API. */
static int process(secp521r1_musig_session *session, secp521r1_musig_pubnonce pairs[2],
                   unsigned char wire[2][132]) {
    secp521r1_musig_aggnonce sum;
    const secp521r1_musig_pubnonce *inputs[] = {&pairs[0], &pairs[1]};
    CHECK(memcmp(wire[0], wire[1], 132) != 0);
    CHECK(secp521r1_musig_pubnonce_parse(ctx, &pairs[0], wire[0]));
    CHECK(secp521r1_musig_pubnonce_parse(ctx, &pairs[1], wire[1]));
    CHECK(secp521r1_musig_nonce_agg(ctx, &sum, inputs, 2));
    return secp521r1_musig_nonce_process(ctx, session, &sum, msg, sizeof(msg), &roster, NULL);
}

int wallet_round(unsigned char out[132], unsigned char random[64]) {
    secp521r1_musig_secnonce secret[2];
    secp521r1_musig_pubnonce pairs[2];
    secp521r1_musig_partial_sig shares[2];
    const secp521r1_musig_partial_sig *inputs[] = {&shares[0], &shares[1]};
    secp521r1_musig_session session;
    unsigned char wire[2][132], partials[2][66];
    int i;
    for (i = 0; i < 2; i++) {
        CHECK(secp521r1_musig_nonce_gen(ctx, &secret[i], &pairs[i], random + 32*i,
              secrets[i], &keys[i], msg, sizeof(msg), &roster));
        CHECK(secp521r1_musig_pubnonce_serialize(ctx, wire[i], &pairs[i]));
    }
    for (i = 0; i < 2; i++) {
        CHECK(process(&session, pairs, wire));
        CHECK(secp521r1_musig_partial_sign(ctx, &shares[i], &secret[i], &signers[i],
              &roster, &session));
        CHECK(secp521r1_musig_partial_sig_verify(ctx, &shares[i], &pairs[i], &keys[i],
              &roster, &session));
        CHECK(secp521r1_musig_partial_sig_serialize(ctx, partials[i], &shares[i]));
    }
    CHECK(process(&session, pairs, wire));
    for (i = 0; i < 2; i++) {
        CHECK(secp521r1_musig_partial_sig_parse(ctx, &shares[i], partials[i]));
        CHECK(secp521r1_musig_partial_sig_verify(ctx, &shares[i], &pairs[i], &keys[i],
              &roster, &session));
    }
    CHECK(secp521r1_musig_partial_sig_agg(ctx, out, &session, inputs, 2));
    return wallet_verify(out, 1);
}
