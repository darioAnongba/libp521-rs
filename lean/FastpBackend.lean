import Wire

-- Shared numerical model of the fastp adapter, instantiated at each
-- pinned draft. The field operations and curve laws are assumptions.
open P521 P521.Spec
namespace Fastp
set_option exponentiation.threshold 2048

-- Digits are in processing order (least significant first). Each triple
-- contains an input byte, a modulus byte and an output byte.
structure Digit where
  x : Int
  modulus : Int
  out : Int

def value (field : Digit → Int) : List Digit → Int
  | [] => 0
  | d :: tail => field d + 256 * value field tail

-- Applying the signed carry and subtracting a multiple of a modulus byte
-- leaves an output byte and the carry into the next column. Kani checks
-- this identity for the actual Rust operation and bounds both carries.
def steps (q : Int) : List Digit → Int → Int → Prop
  | [], carry, final => final = carry
  | d :: tail, carry, final =>
      ∃ next, d.out + 256 * next = d.x - q*d.modulus + carry ∧
        steps q tail next final

theorem subtraction (q : Int) (ds : List Digit) (carry final : Int)
    (h : steps q ds carry final) :
    value Digit.out ds + 256^ds.length * final =
      value Digit.x ds - q * value Digit.modulus ds + carry := by
  induction ds generalizing carry with
  | nil => simp only [steps] at h; simp [value,h]
  | cons d tail ih =>
    obtain ⟨next, first, rest⟩ := h
    have eq := ih next rest
    simp only [value, List.length_cons, Int.pow_succ, Int.mul_add, Int.mul_assoc]
    rw [Int.mul_left_comm q 256, Int.mul_left_comm _ 256 final]
    omega

theorem subtract_exact (q : Int) (ds : List Digit) (h : steps q ds 0 0) :
    value Digit.out ds = value Digit.x ds - q * value Digit.modulus ds := by
  simpa using subtraction q ds 0 0 h

-- The first seven bits select q. After subtracting q*n the result fits in
-- [0,2*n), so one comparison and optional subtraction finish the reduction.
def reduce (x : Nat) := Wire.once (x - (x / 2^521) * n)

theorem bounds (x : Nat) (size : x < 2^528) :
    x / 2^521 ≤ 127 ∧ (x / 2^521) * n ≤ x ∧ x - (x / 2^521) * n < 2*n := by
  unfold n
  omega

theorem reduce_exact (x : Nat) (size : x < 2^528) : reduce x = x % n := by
  obtain ⟨_, le, lt⟩ := bounds x size
  let y := x - (x / 2^521) * n
  have h : y % n = x % n := by
    conv => rhs; rw [← Nat.sub_add_cancel le]
    exact (Nat.add_mul_mod_self_right y (x / 2^521) n).symm
  change Wire.once y = _
  rw [← h]
  unfold Wire.once
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ y)]
    exact (Nat.mod_eq_of_lt (by unfold y; omega)).symm

-- Connect a completed bytewise pass to the natural-number model. The
-- second pass is the same subtraction with multiplier one if needed.
theorem loop_reduce (x : Nat) (size : x < 2^528) (first : List Digit)
    (input : value Digit.x first = x) (order : value Digit.modulus first = n)
    (ran : steps (x / 2^521 : Nat) first 0 0) :
    Wire.once (value Digit.out first).toNat = x % n := by
  rw [subtract_exact _ _ ran, input, order, ← Int.natCast_mul, ← Int.ofNat_sub (bounds x size).2.1,
    Int.toNat_natCast]
  exact reduce_exact x size

theorem high_bits (b : UInt8) (xs : List UInt8) (size : xs.length = 65) :
    num (b :: xs).toArray / 2^521 = b.toNat / 2 := by
  have h := num_tail_bound xs
  rw [size] at h
  rw [num_cons, size]
  omega

def drawBytes (bs : Bytes) := reduce (if Wire.masked then Wire.mask bs else num bs)

theorem draw_bytes_exact (bs : Bytes) (size : bs.size = 66) :
    drawBytes bs = Wire.convertDraw bs := by
  have bound := num_tail_bound bs.toList
  rw [Array.toArray_toList, Array.length_toList, size, show 256^66 = 2^528 by decide] at bound
  rw [drawBytes, Wire.convert_correct bs size, Wire.mask_correct bs size]
  apply reduce_exact
  split
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (show 2^521 < 2^528 by decide)
  · exact bound

theorem draw_hash (s : Profile) (width : Wire.Width s) (tag : String) (parts : List Bytes) :
    drawBytes (Wire.transcript s 66 tag parts) = hash s tag parts := by
  rw [← Wire.hash_exact s width, Wire.scalarDraw, Wire.transcript_exact]
  exact draw_bytes_exact _ (width _ _)

theorem short_challenge (bs : Bytes) (size : bs.size = 32) :
    reduce (num (Wire.pad bs)) = num bs % 2^256 := by
  have h := (Wire.short_exact bs size).2.1
  rw [Wire.pad_exact, reduce_exact _ (Nat.lt_trans h (show n < 2^528 by decide)), Nat.mod_eq_of_lt h]
  have bound := num_tail_bound bs.toList
  rw [Array.toArray_toList, Array.length_toList, size, show 256^32 = 2^256 by decide] at bound
  exact (Nat.mod_eq_of_lt bound).symm

-- Expand the weighted sum into two terms per row. A pair satisfying the invariant
-- still satisfies it after processing a list of valid rows.
theorem weighted_fold {S P : Type} [Add S] [Add P] [Mul S] [SMul S P]
    (base : S → P) (add : ∀ a b, base (a + b) = base a + base b)
    (mul : ∀ a s, base (a * s) = a • base s)
    (assoc : ∀ a b c : P, a + (b + c) = a + b + c)
    (distrib : ∀ (a : S) (p q : P), a • (p + q) = a • p + a • q)
    (action : ∀ (a b : S) (p : P), a • (b • p) = (a*b) • p)
    (rows : List (Packed521.Weighted S P)) (s : S) (q : P) (start : base s = q)
    (valid : ∀ w ∈ rows, base w.s = w.r + w.e • w.key) :
    base (rows.foldl (fun z w => z + w.a*w.s) s) =
      rows.foldl (fun p w => p + w.a • w.r + (w.a*w.e) • w.key) q := by
  induction rows generalizing s q with
  | nil => exact start
  | cons w tail ih =>
    simp only [List.foldl_cons]
    apply ih
    · rw [add, start, mul, valid w (by simp), distrib, action, assoc]
    · exact fun v h => valid v (by simp [h])

-- When the same key occurs again, defer its contribution across the
-- next weighted commitment and combine the two coefficients.
theorem coalesce {S P : Type} [Add S] [Add P] [SMul S P]
    (assoc : ∀ a b c : P, a + (b + c) = a + b + c)
    (comm : ∀ a b : P, a + b = b + a)
    (add : ∀ (x y : S) (p : P), (x + y) • p = x • p + y • p)
    (acc key term : P) (x y : S) :
    acc + x • key + term + y • key = acc + term + (x + y) • key := by
  rw [add, ← assoc acc (x • key) term, comm (x • key) term, assoc, assoc]

end Fastp
