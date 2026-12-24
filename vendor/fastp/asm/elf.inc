.macro symbol name
	.globl \name
	.hidden \name
	.type \name, %function
	.p2align 5
\name:
.endm
.macro endsymbol name
	.size \name, . - \name
.endm
/* Text behind all other text, which keeps its place. */
.macro late
	.text 1
.endm
.macro place name
	.globl \name
	.hidden \name
\name:
.endm
.macro rodata
	.section .rodata
.endm
/* x86-64: assemblers fill more than 10 bytes of padding differently. The reference build (GNU as 2.42) begins with
 * data16 cs nopw 0(%rax,%rax), 11 bytes long. gap writes that nop for LLVM (as 4 and 7 bytes) and for GNU as from 2.45 on,
 * if the next multiple of n (16 or 32) from Lstart is at least 11 bytes away, which is when adding 21 reaches 32.
 * The probe and the proofs hold for the bytes of that build; make check-bytes compares those of gcc, clang and rustc. */
.macro gap n
.ifndef .gasversion.
0:	.fill ((-(0b - Lstart) & (\n - 1)) + 21) >> 5, 4, 0x0f2e6666
	.fill ((-(0b - Lstart) & (\n - 1)) + 21) >> 5, 7, 0x841f
.elseif .gasversion. >= 24500
0:	.nops (((-(0b - Lstart) & (\n - 1)) + 21) >> 5) * 11
.endif
.endm
.macro address reg, name
	adrp \reg, \name
	add \reg, \reg, :lo12:\name
.endm
