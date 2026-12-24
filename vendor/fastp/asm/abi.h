/* Says whether the assembly fits the target, as FASTP_X86 and FASTP_ARM of c/machine.h do; chooses the macros of the
 * object format; and marks the object as fit for landing pads, and for shadow stacks (x86-64) or signed return addresses.
 * -DFASTP_NO_ASM leaves all assembly out, FASTP_NO_IFMA, FASTP_NO_AVX2, FASTP_NO_MULX and FASTP_NO_SVE a kind of
 * field, FASTP_NO_ASM384 and FASTP_NO_ASM521 a curve (x86-64). Labels L... serve both formats; on ELF they stay as local
 * symbols. Rust does not read this file: it takes the # lines of the .S files as comments (rust/src/system.rs). */
#if defined(__LP64__) && (defined(__x86_64__) || defined(__AARCH64EL__)) && (defined(__ELF__) || defined(__APPLE__)) && !defined(FASTP_NO_ASM)
#define FASTP_ASM
#endif
#ifdef __ELF__
	.section .note.GNU-stack, "", %progbits
#endif
#if defined(FASTP_ASM) && defined(__APPLE__)
#include "macho.inc"
#elif defined(FASTP_ASM)
#include "elf.inc"
#endif
/* An empty object has the mark too: without it the linker takes the protection from the whole program. */
#if defined(__ELF__) && defined(__LP64__) && (defined(__x86_64__) || defined(__aarch64__))
	.section .note.gnu.property, "a"
	.p2align 3
	.long 4, 16, 5
	.asciz "GNU"
#ifdef __x86_64__
	.long 0xc0000002, 4, 3, 0 /* GNU_PROPERTY_X86_FEATURE_1_AND: IBT, SHSTK */
#else
	.long 0xc0000000, 4, 3, 0 /* GNU_PROPERTY_AARCH64_FEATURE_1_AND: BTI, PAC */
#endif
#endif
/* Rust has its own three macros, which put a prefix before the name. */
.macro function name
	symbol \name
.endm
.macro text name
	place \name
.endm
.macro endfunction name
	endsymbol \name
.endm
