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

-- A trace records every table slot and its conditional-selection bit.
-- Its address projection ignores the bit. Zero selects the identity.
def scan (magnitude : Nat) : List (Nat × Bool) :=
  (List.range 8).map fun j => (j, decide (magnitude = j+1))

def selected (magnitude : Nat) :=
  (scan magnitude).foldl (fun acc entry => if entry.2 then entry.1 + 1 else acc) 0

theorem lookup : ∀ m : Fin 9, selected m.val = m.val := by decide

theorem addresses (m : Nat) : (scan m).map Prod.fst = List.range 8 := by
  simp [scan, Function.comp_def]

-- Model LookupTable.select's signed byte operations, including -8 and
-- the identity. The conditional below specifies the result of the final
-- conditional assignment, with no timing claim about its implementation.
def signMask (d : Int) : Int8 := d.toInt8 >>> 7

def magnitude (d : Int) : Nat :=
  let mask := signMask d
  ((d.toInt8 + mask) ^^^ mask).toUInt8.toNat

def select (d : Int) : Int :=
  let point : Int := selected (magnitude d)
  if signMask d &&& 1 = 1 then -point else point

theorem signed_lookup (d : Int) (lo : -8 ≤ d) (hi : d ≤ 8) :
    select d = d := by
  have all : ∀ i : Fin 17, select ((i.val : Int) - 8) = (i.val : Int) - 8 := by decide
  let i : Fin 17 := ⟨(d + 8).toNat, by omega⟩
  have h : (i.val : Int) - 8 = d := by simp only [i]; omega
  simpa only [h] using all i

-- Input bytes are least significant first after reversing the field repr.
-- Each table is spaced by eight doublings. Even and odd nibbles use
-- separate accumulators, with the final carry in the even accumulator.
def value : List UInt8 → Int
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

def accum : List UInt8 → Nat → Int × Int
  | [], c => (select c,0)
  | b :: bs, c =>
    let lo := b.toNat % 16 + c
    let hi := b.toNat / 16 + carry lo
    let rest := accum bs (carry hi)
    (select (digit lo) + 256 * rest.1, select (digit hi) + 256 * rest.2)

theorem recombine (bs : List UInt8) (c : Nat) (hc : c ≤ 1) :
    (accum bs c).1 + 16 * (accum bs c).2 = value bs + c := by
  induction bs generalizing c with
  | nil => simp [accum, value, signed_lookup (c : Int) (by omega) (by omega)]
  | cons b bs ih =>
    let lo := b.toNat % 16 + c
    let hi := b.toNat / 16 + carry lo
    have hb := b.toNat_lt
    have low := bounds lo (by unfold lo; omega)
    have high := bounds hi (by unfold hi; omega)
    have rest := ih (carry hi) high.1
    change select (digit lo) + 256 * (accum bs (carry hi)).1 +
      16 * (select (digit hi) + 256 * (accum bs (carry hi)).2) =
        b.toNat + 256 * value bs + c
    rw [signed_lookup _ low.2.1 (by omega), signed_lookup _ high.2.1 (by omega)]
    unfold digit
    unfold hi lo at *
    omega

-- The top byte of a 521-bit scalar has at most bit 520 set. Even an
-- incoming carry cannot reach its high nibble or the extra carry slot.
theorem top_byte (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    let lo := b % 16 + c
    let hi := b / 16 + carry lo
    digit lo = (b : Int) + c ∧ digit hi = 0 ∧ carry hi = 0 := by
  dsimp only
  unfold digit carry
  omega

-- First table 66 for the carry, then the odd and even digit of each byte.
def windows :=
  (66,132) :: (List.range 66).reverse.flatMap (fun i => [(i,2*i+1),(i,2*i)])

def trace (digits : Nat → Int) :=
  windows.flatMap fun (i,j) =>
    (scan (magnitude (digits j))).map fun entry => (i,entry.1)

theorem full_scan (d : Nat → Int) :
    trace d = windows.flatMap (fun w => (List.range 8).map (Prod.mk w.1)) := by
  have fixed (i m : Nat) :
      (scan m).map (fun entry => (i,entry.1)) = (List.range 8).map (Prod.mk i) := by
    simp [scan, Function.comp_def]
  simp only [trace, fixed]

theorem same_reads (d e : Nat → Int) : trace d = trace e := by
  rw [full_scan, full_scan]

-- Count table entries in the logical trace, not hardware memory loads.
theorem entries (d : Nat → Int) : (trace d).length = 1064 := by
  have count (ws : List (Nat × Nat)) :
      (ws.flatMap (fun w => (List.range 8).map (Prod.mk w.1))).length = 8 * ws.length := by
    induction ws with
    | nil => rfl
    | cons head tail ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
        List.length_cons]
      omega
  rw [full_scan, count]
  simp [windows, List.length_flatMap]
  decide

end Generator
