import Wide

/- Integer interpretation of the 9 × 1 product, ten-word borrow chain
   and signed selections checked in verify/wide.rs. -/
namespace Packed521.Scalar.Inversion.Products
open Wide
set_option exponentiation.threshold 2048

-- In the last position emit the carry as the extra word.
def widen : Nat → Int → Int → Int → Int
  | 0, _, _, c => c
  | k+1, x, y, c =>
    let t := x % base * y + c
    t % base + base * widen k (x/base) y (t/base)

theorem mac_bounds {x y c : Int} (hy : 0 ≤ y ∧ y < base) (hc : 0 ≤ c ∧ c < base) :
    let t := x % base * y + c
    0 ≤ t ∧ t < base^2 ∧ 0 ≤ t/base ∧ t/base < base := by
  have hx := Int.emod_lt_of_pos x (show 0 < base by decide)
  have xp := Int.emod_nonneg x (show base ≠ 0 by decide)
  have a := Int.mul_nonneg xp hy.1
  have b := Int.mul_le_mul_of_nonneg_right (show x % base ≤ base-1 by omega) hy.1
  dsimp only [base] at *
  omega

theorem widen_eq (k : Nat) (x y c : Int) (hx : 0 ≤ x ∧ x < base^k)
    (hy : 0 ≤ y ∧ y < base) (hc : 0 ≤ c ∧ c < base) :
    widen k x y c = x*y+c := by
  induction k generalizing x c with
  | zero =>
    rw [Int.pow_zero] at hx
    simp [widen, show x = 0 by omega]
  | succ k ih =>
    have ht := mac_bounds (x := x) hy hc
    rw [Int.pow_succ] at hx
    have small : 0 ≤ x/base ∧ x/base < base^k := by unfold base at *; omega
    have prod := Int.emod_add_mul_ediv (x%base*y+c) base
    have lo := Int.emod_add_mul_ediv x base
    simp only [widen, ih _ _ small ht.2.2]
    grind

-- The Rust mask crossing the Uint boundary encodes one borrow bit.
def subtract : Nat → Int → Int → Int → Int × Bool
  | 0, _, _, b => (0, decide (b = 1))
  | k+1, x, y, b =>
    let t := base + x%base - y%base - b
    let hi := subtract k (x/base) (y/base) (if t < base then 1 else 0)
    (t%base + base * hi.1, hi.2)

def sub (k : Nat) (x y b : Int) :=
  let out := subtract k x y b
  out.1 - if out.2 then base^k else 0

theorem sub_spec (k : Nat) (x y b : Int) (hx : 0 ≤ x ∧ x < base^k)
    (hy : 0 ≤ y ∧ y < base^k) (hb : 0 ≤ b ∧ b ≤ 1) :
    sub k x y b = x-y-b ∧ 0 ≤ (subtract k x y b).1 ∧ (subtract k x y b).1 < base^k := by
  unfold sub
  induction k generalizing x y b with
  | zero =>
    rw [Int.pow_zero] at hx hy
    simp only [subtract, Int.pow_zero, decide_eq_true_eq]
    split <;> omega
  | succ k ih =>
    rw [Int.pow_succ] at hx hy
    have sx : 0 ≤ x/base ∧ x/base < base^k := by unfold base at *; omega
    have sy : 0 ≤ y/base ∧ y/base < base^k := by unfold base at *; omega
    let t := base + x%base - y%base - b
    have h := ih _ _ (if t < base then 1 else 0) sx sy (by split <;> decide)
    dsimp only [t] at h
    dsimp only [subtract, Int.pow_succ]
    by_cases lo : base + x%base - y%base - b < base <;> simp only [lo, ↓reduceIte] at h ⊢
    all_goals
      split <;> rename_i hbit <;> simp [hbit] at h <;> unfold base at * <;> omega

theorem sub_eq (k : Nat) (x y b : Int) (hx : 0 ≤ x ∧ x < base^k)
    (hy : 0 ≤ y ∧ y < base^k) (hb : 0 ≤ b ∧ b ≤ 1) :
    sub k x y b = x-y-b := (sub_spec k x y b hx hy hb).1

theorem borrow_iff (k : Nat) (x y : Int) (hx : 0 ≤ x ∧ x < base^k)
    (hy : 0 ≤ y ∧ y < base^k) :
    (subtract k x y 0).2 = true ↔ x < y := by
  have h := sub_spec k x y 0 hx hy (by decide)
  dsimp only [sub] at h
  by_cases bit : (subtract k x y 0).2 = true <;> simp [bit] at h ⊢ <;> omega

def mag (x : Int) := if x < 0 then -x else x
def signed (s : Bool) (x : Int) := if s then -x else x

-- Each input magnitude occupies nine words. The coefficient is an
-- unsigned word after taking the absolute value of an i64.
def product (x c : Int) := widen 9 (mag x) (mag c) 0
def negative (x c : Int) := (decide (x < 0)) ^^ (decide (c < 0))

def Input (x : Int) := -(order:Int) ≤ x ∧ x ≤ order
def Coef (c : Int) := -(2^62) ≤ c ∧ c ≤ 2^62
def Small (x : Int) := 0 ≤ x ∧ x < width/2

theorem product_ok {x c : Int} (hx : Input x) (hc : Coef c) :
    Small (product x c) ∧ signed (negative x c) (product x c) = c*x := by
  have a : 0 ≤ mag x ∧ mag x ≤ order := by unfold Input mag at *; split <;> omega
  have b : 0 ≤ mag c ∧ mag c ≤ 2^62 := by unfold Coef mag at *; split <;> omega
  have u : (order:Int) < base^9 := by decide
  have v : (2:Int)^62 < base := by decide
  unfold product
  rw [widen_eq _ _ _ _ (by omega) (by omega) (by unfold base; omega), Int.add_zero]
  constructor
  · have le := Int.mul_le_mul_of_nonneg_left b.2 a.1
    have lim := Int.mul_le_mul_of_nonneg_right a.2 (show (0:Int) ≤ 2^62 by decide)
    have lt : (order:Int) * 2^62 < width/2 := by decide
    exact ⟨Int.mul_nonneg a.1 b.1, by omega⟩
  · by_cases h : x < 0 <;> by_cases j : c < 0 <;>
      simp [signed, negative, mag, h, j, Int.mul_comm, Int.mul_neg]

theorem sub10 (x y : Int) (a : 0 ≤ x ∧ x < width) (b : 0 ≤ y ∧ y < width) :
    sub 10 x y 0 = x-y := by
  rw [sub_eq _ _ _ _ a b (by decide), Int.sub_zero]

-- Equal signs add via subtraction of the two's complement. Otherwise
-- the borrow selects the larger magnitude's sign. Either zero sign
-- decodes to the integer zero.
def combine (x y : Int) (s t : Bool) :=
  let z := sub 10 x (if s = t then (-y) % width else y) 0
  let wrapped := z % width
  if s ≠ t ∧ z < 0 then signed t (-(wrapped) % width) else signed s wrapped

theorem combine_eq {x y : Int} (s t : Bool) (a : Small x) (b : Small y) :
    combine x y s t = signed s x + signed t y := by
  have hx : 0 ≤ x ∧ x < width := by unfold Small at *; omega
  have hy : 0 ≤ y ∧ y < width := by unfold Small at *; omega
  have ne : 0 ≤ -y % width ∧ -y % width < width := by unfold width; omega
  cases s <;> cases t <;>
    simp [combine, signed, sub10 _ _ hx hy, sub10 _ _ hx ne] <;>
    unfold Small width at * <;> try split
  all_goals omega

def linear (x y c d : Int) :=
  combine (product x c) (product y d) (negative x c) (negative y d)

theorem linear_eq {x y c d : Int} (hx : Input x) (hy : Input y) (hc : Coef c) (hd : Coef d) :
    linear x y c d = c*x + d*y := by
  obtain ⟨a,b⟩ := product_ok hx hc
  obtain ⟨e,f⟩ := product_ok hy hd
  unfold linear
  rw [combine_eq _ _ a e, b, f]

-- The corrected value has magnitude below the order, so the last
-- conditional subtraction returns the original magnitude. The Rust
-- harness also checks the general case with an incoming high bit.
def reduce (z : Int) :=
  let m := mag z
  let (diff, borrow) := subtract 9 m order 0
  if borrow then z else if z < 0 then -diff else diff

theorem reduce_eq {z : Int} (hz : -(order:Int) < z ∧ z < order) : reduce z = z := by
  have h : 0 ≤ mag z ∧ mag z < order := by unfold mag; split <;> omega
  have lim : (order:Int) < base^9 := by decide
  dsimp only [reduce]
  have bit := (borrow_iff 9 (mag z) order (by omega) (by omega)).mpr h.2
  simp [bit]

def clearWords (z p : Int) :=
  let m := z % base * unitInv % base % p
  shifted (sub 10 z (widen 9 order m 0) 0) p

theorem clear_eq {z p : Int} (size : p = 2^62 ∨ p = 2^26)
    (hz : 0 ≤ z ∧ z < p*order) : clearWords z p = corrected z p := by
  let m := z % base * unitInv % base % p
  have hp : 0 < p := by omega
  have small : p < base := by rcases size with rfl | rfl <;> decide
  have bound : p*order < width := by rcases size with rfl | rfl <;> decide
  have hn : (0:Int) < order := by decide
  have hm : 0 ≤ m ∧ m < p :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩
  have prod : widen 9 order m 0 = m*order := by
    rw [widen_eq _ _ _ _ (by decide) (by omega) (by decide), Int.add_zero, Int.mul_comm]
  have lo := Int.mul_nonneg hm.1 (Int.le_of_lt hn)
  have hi := Int.mul_lt_mul_of_pos_right hm.2 hn
  change shifted (sub 10 z (widen 9 order m 0) 0) p = shifted (z - m*order) p
  rw [prod, sub10 _ _ (by omega) (by omega)]

def correct (z p : Int) :=
  reduce (if z < 0 then -clearWords (-z) p else clearWords z p)

theorem correct_eq {z p : Int} (size : p = 2^62 ∨ p = 2^26)
    (small : -(p*order) < z ∧ z < p*order) :
    correct z p = signedCorrection z p := by
  have inv : unitInv * order % p = 1 := by
    rcases size with rfl | rfl
    · exact unit62
    · exact unit26
  have bound := (adjust_ok (by decide) (by omega) inv small).2
  rw [← signed_eq _ _ size small] at bound
  have e : correct z p = reduce (signedCorrection z p) := by
    unfold correct signedCorrection
    split <;> rw [clear_eq size (by omega)]
  rw [e, reduce_eq bound]

-- Use the same columns as Jump.lean. The matrix, remainders and both
-- coefficient pairs are all bounded before the calls to linear.
def execute (s a b : State) (k : Nat) : State :=
  ⟨a.delta,
    shifted (linear s.f s.g a.d b.d) (2^k), shifted (linear s.f s.g a.e b.e) (2^k),
    correct (linear s.d s.e a.d b.d) (2^k), correct (linear s.d s.e a.e b.e) (2^k)⟩

theorem entries (s : State) (k : Nat) (size : k = 62 ∨ k = 26)
    (d e : Int) (hd : 0 ≤ d ∧ d ≤ 1) (he : 0 ≤ e ∧ e ≤ 1) :
    let a := jump {s with d := d, e := e} k
    Coef a.d ∧ Coef a.e := by
  have init : Bounds {s with d := d, e := e} 1 (mag s.delta) := by
    dsimp only [Bounds, mag]; split <;> omega
  have j := jump_bounds init k
  have u : (2:Int)^k ≤ 2^62 := by rcases size with rfl | rfl <;> decide
  dsimp only [Coef]
  unfold Bounds at j
  omega

def round (s : State) (k : Nat) :=
  execute s (jump {s with d := 1, e := 0} k) (jump {s with d := 0, e := 1} k) k

theorem round_eq {x : Nat} (hx : x < order) (r k : Nat) (size : k = 62 ∨ k = 26) :
    round (full x r) k = batch order unitInv k (full x r) := by
  let s := full x r
  have h := full_valid x r
  have fits := fits_full hx r
  have hd : Input s.d := by have := h.dBound; unfold Input s; omega
  have he : Input s.e := by have := h.eBound; unfold Input s; omega
  have a := entries s k size 1 0 (by decide) (by decide)
  have b := entries s k size 0 1 (by decide) (by decide)
  have m := columns s k
  have bound := jump_valid h k
  have power : (2:Int)^k = 2^62 ∨ (2:Int)^k = 2^26 := by
    rcases size with rfl | rfl <;> simp
  rw [← Wide.batch_eq hx k size]
  dsimp only [round, execute, Wide.execute]
  rw [linear_eq fits.1 fits.2 a.1 b.1, linear_eq fits.1 fits.2 a.2 b.2,
    linear_eq hd he a.1 b.1, linear_eq hd he a.2 b.2, ← m.first, ← m.second,
    correct_eq power bound.dBound, correct_eq power bound.eBound]

def rounds (x : Nat) : Nat → State
  | 0 => start x
  | r+1 => round (rounds x r) 62

theorem rounds_eq {x : Nat} (hx : x < order) (r : Nat) : rounds x r = full x r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [rounds, ih, round_eq hx r 62 (by decide), full]

def runWords (x : Nat) := round (rounds x (steps/62)) (steps%62)

theorem run_eq {x : Nat} (hx : x < order) : runWords x = run x := by
  rw [runWords, rounds_eq hx, round_eq hx _ _ (by decide), run]

-- Normalization selects n-|d| only for a nonzero magnitude and
-- differing signs. An implementation's negative zero also maps to zero.
def normalize (x : Int) (s f : Bool) :=
  if s ≠ f ∧ x ≠ 0 then sub 9 order x 0 else x

theorem normalize_eq {x : Int} (s f : Bool) (h : 0 ≤ x ∧ x < order) :
    normalize x s f = norm order (signed f (signed s x)) := by
  have lim : (order:Int) < base^9 := by decide
  unfold normalize
  rw [sub_eq _ _ _ _ (by omega) (by omega) (by decide)]
  cases s <;> cases f <;> simp [norm,signed] <;> try split
  all_goals omega

def finishWords (x : Nat) (s : State) : Option Nat :=
  if x ≠ 0 ∧ (s.f = 1 ∨ s.f = -1) then
    some (normalize (mag s.d) (decide (s.d < 0)) (decide (s.f < 0))).toNat
  else none

def invertWords (x : Nat) := finishWords x (runWords x)

theorem invert_eq {x : Nat} (hx : x < order) : invertWords x = invert x := by
  have hd := (run_valid x).dBound
  have bound : 0 ≤ mag (run x).d ∧ mag (run x).d < order := by unfold mag; split <;> omega
  have val : ∀ z, signed (decide (z < 0)) (mag z) = z := by
    intro z; by_cases h : z < 0 <;> simp [signed,mag,h]
  unfold invertWords invert finishWords finish
  rw [run_eq hx, normalize_eq _ _ bound, val]
  simp [signed]

end Packed521.Scalar.Inversion.Products
