#include <stddef.h>
#include <valgrind/memcheck.h>

void mark_secret(void *p, size_t n) { VALGRIND_MAKE_MEM_UNDEFINED(p, n); }
void mark_public(void *p, size_t n) { VALGRIND_MAKE_MEM_DEFINED(p, n); }

unsigned read_vbits(const void *p, unsigned char *out, size_t n) {
    return VALGRIND_GET_VBITS(p, out, n);
}
