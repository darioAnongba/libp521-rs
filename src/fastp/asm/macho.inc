.macro symbol name
	.globl _\name
	.private_extern _\name
	.p2align 5
_\name:
.endm
.macro endsymbol name
.endm
.macro late
	.text
.endm
.macro place name /* an entry of its own would let the linker part the text */
	.globl _\name
	.private_extern _\name
	.alt_entry _\name
0:	.set _\name, 0b
.endm
.macro rodata
	.section __TEXT, __const
.endm
/* Empty: LLVM before 17 cannot compute the distances of elf.inc here. */
.macro gap n
.endm
.macro address reg, name
	adrp \reg, \name@PAGE
	add \reg, \reg, \name@PAGEOFF
.endm
