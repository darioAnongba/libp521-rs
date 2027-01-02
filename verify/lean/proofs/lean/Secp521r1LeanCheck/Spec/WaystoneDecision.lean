import Secp521r1LeanCheck.Spec.WaystoneWire
import Secp521r1LeanCheck.Spec.WaystoneHash
import Secp521r1LeanCheck.Spec.WaystoneGroup

/-!
A verifier specified on canonical integers. Both kernels supply their
usual integers, words, byte strings and field arithmetic. The final
rule contains the curve equation, group law and hash computation.
-/
namespace WaystoneDecision

variable {N B F P T : Type}
variable (lit : Nat → N) (plus sub mul div rem pow : N → N → N)
variable (empty : B) (byte : N → B) (cat : B → B → B)
variable (read : (N → N → N) → N → B → N)
variable (both : T → T → T) (existsN : (N → T) → T)
variable (le lt eq : N → N → T) (eqBytes : B → B → T)
variable (cast : N → F) (fsub fmul fdiv : F → F → F)
variable (inf : P) (aff : F → F → P) (view : P → (F → F → P) → P → P)
variable (branch : F → F → P → P → P) (iter : (P → P) → P → N → P) (same : P → P → T)

-- Use the same four coordinates for the encoding and the group check.
-- Every field input has a canonical representative below p.
noncomputable def rule (digest : B → B) (pk msg sig : B) : T :=
  let field := fun n => cast (lit n)
  let add := WaystoneGroup.add field fsub fmul fdiv inf aff view branch
  let scale := WaystoneGroup.scale field fsub fmul fdiv inf aff view branch iter
  let g := aff (cast (WaystoneWire.gx lit plus mul)) (cast (WaystoneWire.gy lit plus mul))
  let valid := WaystoneWire.affine lit plus mul rem both le lt eq
  let enc := WaystoneWire.point lit plus mul div rem pow empty byte cat
  let encSig := WaystoneWire.signature lit plus mul div rem pow empty byte cat
  let tag := WaystoneWire.tag lit plus mul div rem empty byte cat
  existsN fun qx => existsN fun qy => existsN fun rx => existsN fun ry => existsN fun s =>
    let q := aff (cast qx) (cast qy)
    let r := aff (cast rx) (cast ry)
    let e := WaystoneWire.challenge lit plus mul cat read digest tag (enc rx ry) pk msg
    both (valid qx qy) <| both (valid rx ry) <|
    both (le (lit (nat_lit 0)) s) <| both (lt s (WaystoneWire.order lit plus mul)) <|
    both (eqBytes (enc qx qy) pk) <| both (eqBytes (encSig rx ry s) sig) <|
    same (scale s g) (add r (scale e q))

-- This is the entry point exported to Rocq. No digest or group
-- operation is an argument of this definition.
noncomputable def accepts {W S : Type}
    (word : N → W) (unsigned : W → N)
    (add xor band bor : W → W → W) (inv : W → W) (shr shl : W → N → W)
    (size : B → N) (replicate : N → N → B) (extract : B → N → N → B)
    (nil : S) (push : S → W → S) (get : S → N → W)
    (tabulate : N → (N → W) → S) (zip : (W → W → W) → S → S → S)
    (fold : (B → W → B) → B → S → B) (loop : N → N → (S → N → S) → S → S) :=
  let num := WaystoneWire.readInt lit plus mul read
  let be := WaystoneWire.bigEndian lit div rem empty byte cat
  let digest := WaystoneHash.digest lit plus sub mul div rem word unsigned add xor band bor inv
    shr shl size empty cat replicate extract num be nil push get tabulate zip fold loop
  rule lit plus mul div rem pow empty byte cat read both existsN le lt eq eqBytes cast
    fsub fmul fdiv inf aff view branch iter same digest

end WaystoneDecision
