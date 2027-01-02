/-!
Both provers interpret the same affine formulas. The host supplies
field arithmetic, a branch on field equality, and the constructors
and eliminator of the raw point type.
-/
namespace WaystoneGroup

variable {F W : Type} (lit : Nat → F) (sub mul div : F → F → F)
variable (inf : W) (aff : F → F → W) (view : W → (F → F → W) → W → W)
variable (ifEq : F → F → W → W → W)

def tangent (x y : F) : W :=
  let two := lit (nat_lit 2)
  let three := lit (nat_lit 3)
  ifEq y (lit (nat_lit 0)) inf <|
    let m := div (sub (mul three (mul x x)) three) (mul two y)
    let u := sub (mul m m) (mul two x)
    aff u (sub (mul m (sub x u)) y)

def add (p q : W) : W :=
  view q (fun x y =>
    view p (fun u v =>
      ifEq x u (ifEq y v (tangent lit sub mul div inf aff ifEq x y) inf) <|
        let m := div (sub v y) (sub u x)
        let a := sub (sub (mul m m) x) u
        aff a (sub (mul m (sub x a)) y)) q) p

def scale {N : Type} (iter : (W → W) → W → N → W) (n : N) (p : W) : W :=
  iter (add lit sub mul div inf aff view ifEq p) inf n

end WaystoneGroup
