import Std

/- Model primeorder 0.14.0 tables/{radix16,lookup,basepoint}.rs.
   The scalar identity uses integers. It assumes a correct group action,
   table initialization and constant-time conditional assignment when
   interpreted as an elliptic-curve operation. -/
namespace Generator

-- Recenter each nibble after adding the incoming carry.
def carry (x : Nat) := (x + 8) / 16
def digit (x : Nat) : Int := (x : Int) - 16 * carry x

theorem bounds (x : Nat) (h : x ≤ 16) :
    carry x ≤ 1 ∧ -8 ≤ digit x ∧ digit x < 8 := by
  unfold digit carry
  omega

-- Input bytes are least significant first after reversing the field repr.
-- Each table is spaced by eight doublings. Even and odd nibbles use
-- separate accumulators, with the final carry in the even accumulator.
def value : List UInt8 → Int
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

def accum : List UInt8 → Nat → Int × Int
  | [], c => (c,0)
  | b :: bs, c =>
    let lo := b.toNat % 16 + c
    let hi := b.toNat / 16 + carry lo
    let rest := accum bs (carry hi)
    (digit lo + 256 * rest.1, digit hi + 256 * rest.2)

theorem recombine (bs : List UInt8) (c : Nat) (hc : c ≤ 1) :
    (accum bs c).1 + 16 * (accum bs c).2 = value bs + c := by
  induction bs generalizing c with
  | nil => simp [accum, value]
  | cons b bs ih =>
    let lo := b.toNat % 16 + c
    let hi := b.toNat / 16 + carry lo
    have hb := b.toNat_lt
    have low := bounds lo (by unfold lo; omega)
    have high := bounds hi (by unfold hi; omega)
    have rest := ih (carry hi) high.1
    change digit lo + 256 * (accum bs (carry hi)).1 +
      16 * (digit hi + 256 * (accum bs (carry hi)).2) =
        b.toNat + 256 * value bs + c
    unfold digit
    unfold hi lo at *
    omega

-- A trace records every table slot and its conditional-selection bit.
-- Its address projection ignores the bit. Zero selects the identity.
def scan (magnitude : Nat) : List (Nat × Bool) :=
  (List.range 8).map fun j => (j, decide (magnitude = j+1))

def selected (magnitude : Nat) :=
  (scan magnitude).foldl (fun acc entry => if entry.2 then entry.1 + 1 else acc) 0

theorem lookup : ∀ m : Fin 9, selected m.val = m.val := by decide

theorem addresses (m : Nat) : (scan m).map Prod.fst = List.range 8 := by
  simp [scan, Function.comp_def]

-- First table 66 for the carry, then the odd and even digit of each byte.
def windows :=
  (66,132) :: (List.range 66).reverse.flatMap (fun i => [(i,2*i+1),(i,2*i)])

def trace (digits : Nat → Int) :=
  windows.flatMap fun (i,j) =>
    (scan (digits j).natAbs).map fun entry => (i,entry.1)

theorem same_reads (d e : Nat → Int) : trace d = trace e := by
  have fixed (i m : Nat) :
      (scan m).map (fun entry => (i,entry.1)) = (List.range 8).map (Prod.mk i) := by
    simp [scan, Function.comp_def]
  simp only [trace, fixed]

end Generator
