import Scalar

/- P-521 scalar arithmetic in crypto-bigint 0.7.12, modular/{mul,reduction}.rs.
   One word is consumed per round. Model the accumulator as an unbounded
   integer and prove the bounds needed by the nine-word implementation. -/
namespace Packed521.Scalar.Montgomery
set_option exponentiation.threshold 2048

def B : Nat := 2^64

theorem radix_eq : B^9 = radix := by decide
theorem negInv_word : negInv < B := by decide
theorem negInv_ok : (1 + negInv * order) % B = 0 := by decide
theorem r2_lt : r2 < order := by decide
theorem two_orders_lt : 2 * order < radix := by decide

-- A retrieval column fits in one double word. The returned carry fits
-- in one word, so the same bound applies to the following column.
theorem mac (a b z c : Nat) (ha : a < B) (hb : b < B) (hz : z < B) (hc : c < B) :
    let t := a*b + z + c
    t < B^2 ∧ t / B < B ∧ t % B + B * (t / B) = t := by
  have product := Nat.mul_le_mul (show a ≤ B-1 by omega) (show b ≤ B-1 by omega)
  dsimp only
  have size : B^2 = 2^128 := by decide
  have limit : (B-1)*(B-1) = 2^128 - 2*B + 1 := by decide
  rw [limit] at product
  rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_two, size]
  unfold B at *
  exact ⟨by omega, by omega, Nat.mod_add_div _ _⟩

-- The multiplication loop splits the two double words before adding them.
-- Adding them directly could require 129 bits. Keep the carry bound
-- from the previous column, including when the low halves overflow.
def mulLimb (a u b m z c : Nat) : Nat × Nat :=
  let p := a*b + z
  let q := u*m + c
  let lo := p % B + q % B
  (lo % B, p / B + q / B + lo / B)

-- verify/rows.rs supplies arbitrary products up to this limit. The two
-- products from a real column always satisfy the harness assumptions.
theorem product_limit (a b : Nat) (ha : a < B) (hb : b < B) :
    a*b ≤ (B-1)*(B-1) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem column (a b z u m c : Nat) (ha : a < B) (hb : b < B) (hz : z < B)
    (hu : u < B) (hm : m < B) (hc : c ≤ 2*B-2) :
    let p := a*b + z
    let q := u*m + c
    let lo := p % B + q % B
    let pair := mulLimb a u b m z c
    p < B^2 ∧ q < B^2 ∧ lo < 2*B ∧ pair.2 ≤ 2*B-2 ∧
      pair.1 + B * pair.2 = p + q := by
  have limit : (B-1)*(B-1) = 2^128 - 2*B + 1 := by decide
  have hp := product_limit a b ha hb
  have hq := product_limit u m hu hm
  rw [limit] at hp hq
  dsimp only [mulLimb]
  rw [show B^2 = 2^128 by decide]
  unfold B at *
  omega

-- Model u128::overflowing_add. Kani compares the in-place stores to
-- this separate sum, including the bit above the high half.
def sum129 (p q : Nat) : Nat × Nat :=
  let sum := (p+q) % (B^2)
  let overflow := if p+q < B^2 then 0 else 1
  (sum % B, sum / B + overflow * B)

theorem sum129_eq (p q : Nat) (hp : p < B^2) (hq : q < B^2) :
    sum129 p q = ((p % B + q % B) % B, p/B + q/B + (p % B + q % B)/B) := by
  unfold sum129
  rw [show B^2 = 2^128 by decide] at hp hq ⊢
  unfold B at *
  split <;> apply Prod.ext <;> dsimp only <;> omega

theorem checked_column (a b z u m c : Nat) (ha : a < B) (hb : b < B) (hz : z < B)
    (hu : u < B) (hm : m < B) (hc : c ≤ 2*B-2) :
    sum129 (a*b+z) (u*m+c) = mulLimb a u b m z c := by
  have bounds := column a b z u m c ha hb hz hu hm hc
  exact sum129_eq _ _ bounds.1 bounds.2.1

-- Reassemble a row from least to most significant. Include the last
-- carry so the equation also accounts for overflow above the array.
section
variable (base : Nat) (f : Nat → Nat → Nat → Nat → Nat × Nat)

def row : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, c => c
  | k+1, y, m, z, c =>
    let pair := f (y % base) (m % base) (z % base) c
    pair.1 + base * row k (y / base) (m / base) (z / base) pair.2

theorem row_exact (a u limit : Nat) (pos : 0 < base)
    (ok : ∀ b m z c, b < base → m < base → z < base → c ≤ limit →
      (f b m z c).2 ≤ limit ∧
      (f b m z c).1 + base * (f b m z c).2 = a*b + z + (u*m + c))
    (k y m z c : Nat) (hy : y < base^k) (hm : m < base^k) (hz : z < base^k)
    (hc : c ≤ limit) :
    row base f k y m z c = a*y + z + (u*m + c) := by
  induction k generalizing y m z c with
  | zero =>
    simp only [Nat.pow_zero] at hy hm hz
    simp [row, show y = 0 by omega, show z = 0 by omega, show m = 0 by omega]
  | succ k ih =>
    have smaller (x : Nat) (h : x < base^(k+1)) : x / base < base^k :=
      (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.pow_succ] at h)
    obtain ⟨carry, word⟩ := ok _ _ _ _ (Nat.mod_lt y pos) (Nat.mod_lt m pos)
      (Nat.mod_lt z pos) hc
    rw [row, ih _ _ _ _ (smaller _ hy) (smaller _ hm) (smaller _ hz) carry]
    have ya := congrArg (a * ·) (Nat.mod_add_div y base)
    have mu := congrArg (u * ·) (Nat.mod_add_div m base)
    rw [Nat.mul_add] at ya mu
    rw [← ya, ← mu, Nat.mul_add base, Nat.mul_add base, Nat.mul_add base,
      Nat.mul_left_comm base a, Nat.mul_left_comm base u]
    conv => rhs; rw [← Nat.mod_add_div z base]
    omega
end

-- Only the low word of the intermediate sum is needed to cancel it.
def factor (t : Nat) := t % B * negInv % B

theorem low_word (z a y : Nat) :
    factor (z + a*y) = ((z % B + a*(y % B)) % B * negInv) % B := by
  unfold factor
  rw [Nat.mod_add_mod, ← Nat.add_mod_mod _ (a * (y % B)), Nat.mul_mod_mod, Nat.add_mod_mod]

theorem cancel (t : Nat) : (t + factor t * order) % B = 0 := by
  unfold factor
  rw [Nat.mod_mul_mod, ← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod]
  have h : t + t * (negInv * order) = t * (1 + negInv * order) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_assoc, h, ← Nat.mul_mod_mod,
    negInv_ok, Nat.mul_zero, Nat.zero_mod]

def step (z a y : Nat) :=
  let t := z + a * y
  (t + factor t * order) / B

-- Assemble all nine columns, discard the cancelled low word and recover
-- the integer step used by the outer induction.
theorem row_step (z a y : Nat) (hz : z < radix) (ha : a < B) (hy : y < radix) :
    let u := factor (z + a*y)
    row B (mulLimb a u) 9 y order z 0 / B = step z a y := by
  let u := factor (z + a*y)
  have hu : u < B := Nat.mod_lt _ (by decide)
  have eq := row_exact B (mulLimb a u) a u (2*B-2) (by decide)
    (fun b m t c hb hm ht hc => (column a b t u m c ha hb ht hu hm hc).2.2.2)
    9 y order z 0 (by rwa [radix_eq]) (by decide) (by rwa [radix_eq]) (by decide)
  dsimp only
  rw [eq, Nat.add_zero, Nat.add_comm (a*y)]
  rfl

-- Retrieval uses a single multiply-add per column. The input digit is
-- the initial carry, so the second product in the multiplication loop disappears.
def retrieveLimb (u _ m z c : Nat) : Nat × Nat :=
  let t := u*m + z + c
  (t % B, t / B)

theorem retrieve_step (z a : Nat) (hz : z < radix) (ha : a < B) :
    let u := factor (z + a)
    row B (retrieveLimb u) 9 0 order z a / B = step z a 1 := by
  let u := factor (z + a)
  have hu : u < B := Nat.mod_lt _ (by decide)
  have eq := row_exact B (retrieveLimb u) 0 u (B-1) (by decide)
    (fun b m t c _ hm ht hc => by
      have pos : 0 < B := by decide
      have h := mac u m t c hu hm ht (by omega)
      simp only [retrieveLimb, Nat.zero_mul, Nat.zero_add]
      exact ⟨by have := h.2.1; omega, h.2.2.trans (by ac_rfl)⟩)
    9 0 order z a (by decide) (by decide) (by rwa [radix_eq]) (by omega)
  dsimp only
  rw [eq, Nat.zero_mul, Nat.zero_add, step, Nat.mul_one]
  unfold u
  rw [Nat.add_comm _ a, ← Nat.add_assoc]

theorem step_exact (z a y : Nat) :
    B * step z a y = z + a*y + factor (z + a*y) * order := by
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (cancel _))

theorem step_bound (z a y : Nat) (hz : z < order + y) (ha : a < B) :
    step z a y < order + y := by
  have hq : factor (z + a*y) < B := Nat.mod_lt _ (by decide)
  have hm := Nat.mul_le_mul_right y ha
  have hn := Nat.mul_le_mul_right order hq
  rw [Nat.succ_mul] at hm hn
  unfold step
  rw [Nat.div_lt_iff_lt_mul (by decide), Nat.add_mul, Nat.mul_comm order, Nat.mul_comm y]
  omega

-- No round of a reduced product needs a tenth word in the accumulator.
theorem fits_nine (z a y : Nat) (hz : z < order + y) (ha : a < B) (hy : y < order) :
    step z a y < radix := by
  have h := step_bound z a y hz ha
  have := two_orders_lt
  omega

-- The same recurrence covers import (y = R² mod n) and export (y = 1).
section
variable (b n : Nat) (advance : Nat → Nat → Nat → Nat)

def scan : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, z => z
  | k+1, x, y, z => scan k (x / b) y (advance z (x % b) y)

-- An invariant on the accumulator suffices to replace every round.
theorem scan_eq (other : Nat → Nat → Nat → Nat) (y bound : Nat) (hb : 0 < b)
    (agree : ∀ z a, z < bound → a < b → advance z a y = other z a y)
    (preserve : ∀ z a, z < bound → a < b → other z a y < bound)
    (k x z : Nat) (hz : z < bound) :
    scan b advance k x y z = scan b other k x y z := by
  induction k generalizing x z with
  | zero => rfl
  | succ k ih =>
    rw [scan, scan, agree _ _ hz (Nat.mod_lt x hb)]
    exact ih _ _ (preserve _ _ hz (Nat.mod_lt x hb))

theorem scan_exact (hb : 0 < b)
    (round : ∀ z a y, z < n + y → a < b → advance z a y < n + y ∧
      ∃ u < b, b * advance z a y = z + a*y + u*n)
    (k x y z : Nat) (hx : x < b^k) (hz : z < n + y) :
    scan b advance k x y z < n + y ∧
    ∃ q < b^k, b^k * scan b advance k x y z = z + x*y + q*n := by
  induction k generalizing x z with
  | zero =>
    have : x = 0 := by simp at hx; omega
    exact ⟨hz, 0, by simp, by simp [this, scan]⟩
  | succ k ih =>
    have hdiv : x / b < b^k := (Nat.div_lt_iff_lt_mul hb).mpr
      (by rwa [Nat.pow_succ] at hx)
    obtain ⟨hstep, u, hu, hround⟩ := round z (x % b) y hz (Nat.mod_lt _ hb)
    obtain ⟨bound, q, hq, heq⟩ := ih _ _ hdiv hstep
    refine ⟨bound, u + b*q, ?_, ?_⟩
    · have less := Nat.mul_le_mul_left b hq
      rw [Nat.mul_succ] at less
      rw [Nat.pow_succ']
      omega
    · rw [scan, Nat.pow_succ', Nat.mul_assoc, heq, Nat.mul_add, Nat.mul_add, hround]
      have split := congrArg (· * y) (Nat.mod_add_div x b)
      rw [Nat.add_mul] at split
      rw [Nat.add_mul, ← Nat.mul_assoc b, ← Nat.mul_assoc b q, ← split]
      ac_rfl
end

def result (x y : Nat) := scan B step 9 x y 0

theorem nine (x y : Nat) (hx : x < radix) :
    result x y < order + y ∧
    ∃ q < radix, radix * result x y = x*y + q*order := by
  have h := scan_exact B order step (by decide)
    (fun z a m hz ha => ⟨step_bound z a m hz ha, factor (z + a*m),
      Nat.mod_lt _ (by decide), step_exact z a m⟩)
    9 x y 0 (by rwa [radix_eq]) (Nat.add_pos_left (by decide) _)
  simpa only [radix_eq, Nat.zero_add, result] using h

theorem residue (x y : Nat) (hx : x < radix) :
    result x y % order = decode (x*y) := by
  obtain ⟨q, _, h⟩ := (nine x y hx).2
  have back := decode_encode (result x y)
  unfold encode at back
  rw [Nat.mul_comm, h, Nat.add_mul_mod_self_right] at back
  unfold decode at *
  rw [Nat.mod_mul_mod] at back
  exact back.symm

-- Import multiplies by R², then performs one conditional subtraction.
def correct (z : Nat) := if z < order then z else z - order

theorem correction (z : Nat) (hz : z < 2 * order) :
    correct z = z % order := by
  unfold correct
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem import_exact (x : Nat) (hx : x < radix) :
    correct (result x r2) = encode x := by
  have small := (nine x r2 hx).1
  have hr := r2_lt
  rw [correction _ (by omega), residue _ _ hx]
  unfold decode r2 encode
  rw [Nat.mul_assoc, ← Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc,
    ← Nat.mul_mod_mod radix, inverse_ok, Nat.mul_one, Nat.mul_mod_mod]

-- Retrieval processes x one limb at a time with y = 1. A canonical
-- input ensures that even the uncorrected result is strictly below n.
theorem export_exact (x : Nat) (hx : x < order) :
    result x 1 = decode x := by
  have hr : x < radix := Nat.lt_trans hx (by decide)
  obtain ⟨q, hq, h⟩ := (nine x 1 hr).2
  have small : result x 1 < order := by
    apply Nat.lt_of_mul_lt_mul_left (a := radix)
    rw [h, Nat.mul_one]
    have less := Nat.mul_le_mul_right order hq
    rw [Nat.succ_mul] at less
    omega
  have r := residue x 1 hr
  rwa [Nat.mod_eq_of_lt small, Nat.mul_one] at r

-- Use only the low word to derive u. Store exactly nine words after
-- shifting right one word. The discarded high carry is always zero.
def mulRow (z a y : Nat) :=
  let u := factor (z % B + a*(y % B))
  row B (mulLimb a u) 9 y order z 0 / B % radix

def exportRow (z a _ : Nat) :=
  let u := factor (z % B + a)
  row B (retrieveLimb u) 9 0 order z a / B % radix

theorem mul_rows (x y : Nat) (hy : y < order) : scan B mulRow 9 x y 0 = result x y := by
  apply scan_eq B mulRow step y (order+y) (by decide) _
    (fun z a hz ha => step_bound z a _ hz ha) _ _ _ (Nat.add_pos_left (by decide) _)
  intro z a hz ha
  have h := two_orders_lt
  dsimp only [mulRow, factor]
  rw [← low_word, row_step z a y (by omega) ha (by omega),
    Nat.mod_eq_of_lt (fits_nine z a y hz ha hy)]

-- Interpret the Kani row check as a full scan. Dividing by B
-- discards column zero, and the remaining nine words include the
-- last carry. The accumulator bound excludes an incoming meta-carry.
def checkedRow (z a y : Nat) :=
  let u := factor (z % B + a*(y % B))
  row B (fun b m t c => sum129 (a*b+t) (u*m+c)) 9 y order z 0 / B % radix

theorem checked_rows (x y : Nat) (hy : y < order) :
    scan B checkedRow 9 x y 0 = result x y := by
  apply scan_eq B checkedRow step y (order+y) (by decide) _
    (fun z a hz ha => step_bound z a _ hz ha) _ _ _ (Nat.add_pos_left (by decide) _)
  intro z a hz ha
  let u := factor (z+a*y)
  have hu : u < B := Nat.mod_lt _ (by decide)
  have h := two_orders_lt
  have eq := row_exact B (fun b m t c => sum129 (a*b+t) (u*m+c)) a u (2*B-2) (by decide)
    (fun b m t c hb hm ht hc => by
      rw [checked_column a b t u m c ha hb ht hu hm hc]
      exact (column a b t u m c ha hb ht hu hm hc).2.2.2)
    9 y order z 0 (by rw [radix_eq]; omega) (by decide) (by rw [radix_eq]; omega) (by decide)
  dsimp only [checkedRow, factor]
  rw [← low_word, eq, Nat.add_zero, Nat.add_comm (a*y)]
  exact Nat.mod_eq_of_lt (fits_nine z a y hz ha hy)

-- The special widening-square path applies only to four limbs. With
-- nine limbs RustCrypto passes the same operand twice to the product.
def multiply (x y : Nat) := correct (scan B mulRow 9 x y 0)
def square (x : Nat) := multiply x x

theorem multiply_eq (x y : Nat) (hx : x < radix) (hy : y < order) :
    multiply x y = decode (x*y) := by
  have small := (nine x y hx).1
  rw [multiply, mul_rows _ _ hy, correction _ (by omega), residue x y hx]

theorem canonical_product (x y : Nat) (hx : x < order) (hy : y < order) :
    multiply x y < order := by
  rw [multiply_eq _ _ (Nat.lt_trans hx (by decide)) hy]
  exact Nat.mod_lt _ (by decide)

theorem decoded_product (x y : Nat) (hx : x < order) (hy : y < order) :
    decode (multiply x y) = decode x * decode y % order := by
  rw [multiply_eq _ _ (Nat.lt_trans hx (by decide)) hy]
  unfold decode
  rw [Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [Nat.mul_assoc x y inverse, Nat.mul_assoc x (y*inverse) inverse,
    Nat.mul_assoc x inverse (y*inverse), Nat.mul_comm (y*inverse) inverse]

theorem decoded_square (x : Nat) (hx : x < order) :
    decode (square x) = decode x ^ 2 % order := by
  rw [square, decoded_product _ _ hx hx, Nat.pow_two]

theorem encoded_product (x y : Nat) :
    multiply (encode x) (encode y) = encode (x*y) := by
  have h (z : Nat) : encode z < order := Nat.mod_lt _ (by decide)
  have back := encode_decode (multiply (encode x) (encode y))
  rw [Nat.mod_eq_of_lt (canonical_product _ _ (h x) (h y)),
    decoded_product _ _ (h x) (h y), decode_encode, decode_encode,
    Nat.mod_mul_mod, Nat.mul_mod_mod] at back
  rw [← back]
  exact Nat.mod_mul_mod _ _ _

-- Both operands have square 1 after decoding. Only the larger
-- representative requires subtraction before returning that square.
theorem square_correction_cases :
    result (encode 1) (encode 1) = encode 1 ∧
    result (encode (order-1)) (encode (order-1)) = order + encode 1 := by decide

theorem export_rows (x : Nat) : scan B exportRow 9 x 1 0 = result x 1 := by
  apply scan_eq B exportRow step 1 (order+1) (by decide) _
    (fun z a hz ha => step_bound z a _ hz ha) _ _ _ (by decide)
  intro z a hz ha
  have h := two_orders_lt
  dsimp only [exportRow]
  have low : factor (z % B + a) = factor (z + a) := by
    unfold factor
    rw [Nat.mod_add_mod]
  rw [low, retrieve_step z a (by omega) ha, Nat.mod_eq_of_lt (fits_nine z a 1 hz ha (by decide))]

def store (x : Nat) := multiply x r2
def retrieve (x : Nat) := scan B exportRow 9 x 1 0

theorem store_eq (x : Nat) (hx : x < radix) : store x = encode x := by
  rw [store, multiply, mul_rows _ _ r2_lt, import_exact _ hx]

theorem retrieve_eq (x : Nat) (hx : x < order) : retrieve x = decode x := by
  rw [retrieve, export_rows, export_exact _ hx]

theorem round_trip (x : Nat) (hx : x < order) : retrieve (store x) = x := by
  rw [store_eq _ (Nat.lt_trans hx (by decide)), retrieve_eq (encode x) (Nat.mod_lt _ (by decide)),
    decode_encode, Nat.mod_eq_of_lt hx]

theorem raw_round_trip (x : Nat) (hx : x < order) : store (retrieve x) = x := by
  rw [retrieve_eq x hx, store_eq (decode x)
    (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)), encode_decode, Nat.mod_eq_of_lt hx]

-- Synthetic inputs for the two outcomes of the final subtraction.
theorem correction_cases : result 1 r2 = encode 1 ∧ result inverse r2 = order + 1 := by
  decide

end Packed521.Scalar.Montgomery
