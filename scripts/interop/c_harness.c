/* Bidirectional cross-verification harness against rbitcoin-org/libsecp521r1.
 * Usage:
 *   c_harness --export <file>   Export 64 C-signed tuples (xSHA256, cSHAKE128, SHAKE128)
 *   c_harness --verify <file>   Verify 64 Rust-signed tuples via single + Batch-64 + negative check
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "secp521r1.h"
#include "secp521r1_extrakeys.h"
#include "secp521r1_schnorrsig.h"

#define COUNT 64

static void write_hex(FILE *f, const unsigned char *buf, size_t len) {
    size_t i;
    for (i = 0; i < len; i++) {
        fprintf(f, "%02x", buf[i]);
    }
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int read_hex(const char *s, unsigned char *out, size_t len) {
    size_t i;
    for (i = 0; i < len; i++) {
        int hi = hex_val(s[2 * i]);
        int lo = hex_val(s[2 * i + 1]);
        if (hi < 0 || lo < 0) return 0;
        out[i] = (unsigned char)((hi << 4) | lo);
    }
    return 1;
}

int main(int argc, char **argv) {
    secp521r1_context *ctx;
    unsigned char sk[COUNT][66], sk_typed[COUNT][66], pk[COUNT][66];
    unsigned char msg[COUNT][32], aux[COUNT][32];
    unsigned char sig_xsha[COUNT][131], sig_cshake[COUNT][131], sig_shake[COUNT][131];
    secp521r1_keypair kps[COUNT];
    int i, j;

    if (argc != 3) {
        fprintf(stderr, "usage: %s --export|--verify <path>\n", argv[0]);
        return 1;
    }

    ctx = secp521r1_context_create(SECP521R1_CONTEXT_NONE);
    if (!ctx) return 1;

    if (strcmp(argv[1], "--export") == 0) {
        FILE *f = fopen(argv[2], "w");
        if (!f) {
            perror("fopen");
            secp521r1_context_destroy(ctx);
            return 1;
        }
        for (i = 0; i < COUNT; i++) {
            secp521r1_pubkey p;
            size_t outlen = 66;
            secp521r1_schnorrsig_extraparams ep = SECP521R1_SCHNORRSIG_EXTRAPARAMS_INIT;
            memset(sk[i], 0, 66);
            /* Exercise both s_520 == 0 and s_520 == 1 secret scalars. */
            sk[i][0] = (unsigned char)(i & 1);
            for (j = 1; j < 66; j++) {
                sk[i][j] = (unsigned char)(i * 37 + j * 11 + 1);
            }
            sk_typed[i][0] = (unsigned char)(0x10 | ((sk[i][0] & 1) << 2));
            memcpy(&sk_typed[i][1], &sk[i][1], 65);
            for (j = 0; j < 32; j++) {
                msg[i][j] = (unsigned char)(i * 13 + j * 7);
                aux[i][j] = (unsigned char)(i + j);
            }
            if (!secp521r1_keypair_create(ctx, &kps[i], sk[i]) ||
                !secp521r1_keypair_pub(ctx, &p, &kps[i]) ||
                !secp521r1_ec_pubkey_serialize(ctx, pk[i], &outlen, &p, SECP521R1_EC_PACKED) ||
                outlen != 66) {
                fprintf(stderr, "C keypair init failed at %d\n", i);
                return 2;
            }
            if (!secp521r1_schnorrsig_sign(ctx, sig_xsha[i], msg[i], 32, &kps[i], aux[i])) {
                fprintf(stderr, "C xSHA256 sign failed at %d\n", i);
                return 3;
            }
            ep.noncefp = secp521r1_nonce_function_schnorr_cshake128;
            ep.ndata = aux[i];
            if (!secp521r1_schnorrsig_sign_custom(ctx, sig_cshake[i], msg[i], 32, &kps[i], &ep)) {
                fprintf(stderr, "C cSHAKE128 sign failed at %d\n", i);
                return 4;
            }
            ep.noncefp = secp521r1_nonce_function_schnorr_shake128;
            if (!secp521r1_schnorrsig_sign_custom(ctx, sig_shake[i], msg[i], 32, &kps[i], &ep)) {
                fprintf(stderr, "C SHAKE128 sign failed at %d\n", i);
                return 5;
            }
            write_hex(f, sk_typed[i], 66); fputc(' ', f);
            write_hex(f, pk[i], 66); fputc(' ', f);
            write_hex(f, aux[i], 32); fputc(' ', f);
            write_hex(f, msg[i], 32); fputc(' ', f);
            write_hex(f, sig_xsha[i], 131); fputc(' ', f);
            write_hex(f, sig_cshake[i], 131); fputc(' ', f);
            write_hex(f, sig_shake[i], 131); fputc('\n', f);
        }
        fclose(f);
        secp521r1_context_destroy(ctx);
        return 0;
    }

    if (strcmp(argv[1], "--verify") == 0) {
        FILE *f = fopen(argv[2], "r");
        char line[1024];
        secp521r1_pubkey vkeys[COUNT];
        const secp521r1_pubkey *vkey_ptrs[COUNT];
        unsigned char vsigs[COUNT][131], vmsgs[COUNT][32];
        const unsigned char *vsig_ptrs[COUNT], *vmsg_ptrs[COUNT];
        size_t vmsg_lens[COUNT];
        secp521r1_scratch_space *scratch = secp521r1_scratch_space_create(ctx, 512U * 1024U);
        int count = 0;

        if (!f || !scratch) {
            perror("open/scratch");
            return 1;
        }
        while (fgets(line, sizeof(line), f) && count < COUNT) {
            unsigned char vpk[66];
            char *p1 = strtok(line, " \r\n");
            char *p2 = strtok(NULL, " \r\n");
            char *p3 = strtok(NULL, " \r\n");
            if (!p1 || !p2 || !p3) return 2;
            if (!read_hex(p1, vpk, 66) ||
                !read_hex(p2, vmsgs[count], 32) ||
                !read_hex(p3, vsigs[count], 131)) {
                return 3;
            }
            if (!secp521r1_ec_pubkey_parse(ctx, &vkeys[count], vpk, 66)) {
                fprintf(stderr, "C failed to parse Rust pk #%d\n", count);
                return 4;
            }
            if (!secp521r1_schnorrsig_verify(ctx, vsigs[count], vmsgs[count], 32, &vkeys[count])) {
                fprintf(stderr, "C failed to verify Rust sig #%d\n", count);
                return 5;
            }
            vkey_ptrs[count] = &vkeys[count];
            vsig_ptrs[count] = vsigs[count];
            vmsg_ptrs[count] = vmsgs[count];
            vmsg_lens[count] = 32;
            count++;
        }
        fclose(f);
        if (count != COUNT) {
            fprintf(stderr, "expected %d Rust signatures, got %d\n", COUNT, count);
            return 6;
        }
        if (!secp521r1_schnorrsig_verify_batch(ctx, scratch, vsig_ptrs, vmsg_ptrs, vmsg_lens, vkey_ptrs, COUNT)) {
            fprintf(stderr, "C batch verify failed on valid Rust signatures\n");
            return 7;
        }
        /* Negative check: flipping one bit must fail single and batch verification. */
        vsigs[COUNT - 1][130] ^= 1;
        if (secp521r1_schnorrsig_verify(ctx, vsigs[COUNT - 1], vmsgs[COUNT - 1], 32, &vkeys[COUNT - 1])) {
            fprintf(stderr, "C single verify accepted mutated signature\n");
            return 8;
        }
        if (secp521r1_schnorrsig_verify_batch(ctx, scratch, vsig_ptrs, vmsg_ptrs, vmsg_lens, vkey_ptrs, COUNT)) {
            fprintf(stderr, "C batch verify accepted mutated signature\n");
            return 9;
        }
        secp521r1_scratch_space_destroy(ctx, scratch);
        secp521r1_context_destroy(ctx);
        return 0;
    }

    secp521r1_context_destroy(ctx);
    return 1;
}
