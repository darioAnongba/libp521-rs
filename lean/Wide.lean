import Jump

/- The two 640-bit helpers in verify/wide.rs. The word equations apply
   to every limb, including the join between the two Uint values. -/
namespace Packed521.Scalar.Inversion.Wide
set_option exponentiation.threshold 2048

def base : Int := 2^64
def width : Int := 2^640

-- For word i, scale = base^i. A carry reaches this word if and only
-- if every lower word is zero. This includes the first word.
theorem neg_word (x scale : Int) (pos : 0 < scale) (fits : scale*base ∣ width) :
    ((-x) % width / scale) % base =
      (base-1 - (x / scale % base) + (if scale ∣ x then 1 else 0)) % base := by
  have trim : ∀ z : Int, z % width / scale % base = z / scale % base := by
    intro z
    obtain ⟨d,hd⟩ := fits
    have eq : z = z % width + scale*(base*(d*(z/width))) := by
      have h := Int.emod_add_mul_ediv z width
      rw [← Int.mul_assoc, ← Int.mul_assoc, hd.symm]
      exact h.symm
    conv => rhs; rw [eq]
    rw [Int.add_mul_ediv_left _ _ (by omega), Int.add_mul_emod_self_left]
  rw [trim, Int.neg_ediv, Int.sign_eq_one_of_pos pos]
  unfold base
  split <;> omega

-- A right shift takes the low word of a shifted two-word window.
-- At the top of the array the next word is zero.
theorem shift_word (x scale p : Int) (pos : 0 < scale) (size : p = 2^62 ∨ p = 2^26) :
    let t := x / scale
    ((t / base % base * base + t % base) / p) % base = x / p / scale % base := by
  have comm : x / p / scale = x / scale / p := by
    rw [Int.ediv_ediv_of_nonneg (by omega : 0 ≤ p),
      Int.ediv_ediv_of_nonneg (by omega : 0 ≤ scale), Int.mul_comm]
  rw [comm]
  dsimp only [base]
  rcases size with h | h <;> rw [h] <;> omega

-- Take the magnitude of a potentially borrowed subtraction before
-- shifting. The sign is flipped on borrow, even for negative inputs.
def shifted (z p : Int) :=
  let wrapped := z % width
  if z < 0 then -((-wrapped % width) / p) else wrapped / p

theorem shifted_eq {z p : Int} (small : -width < z ∧ z < width)
    (exactDiv : p ∣ z) : shifted z p = z / p := by
  dsimp only [shifted]
  split
  · have neg : -(z % width) % width = -z := by
      rw [Int.neg_emod_eq_sub_emod, Int.sub_emod_emod, Int.sub_emod_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [neg, Int.neg_ediv]
    simp [exactDiv]
  · rw [Int.emod_eq_of_lt (by omega) small.2]

-- The correction uses only the low word of the magnitude, a wrapping
-- word product, and a mask. A signed negative zero represents zero.
def corrected (z p : Int) :=
  let m := (z % base * unitInv % base) % p
  shifted (z - m * order) p

def signedCorrection (z p : Int) :=
  if z < 0 then -corrected (-z) p else corrected z p

theorem corrected_eq (z p : Int) (size : p = 2^62 ∨ p = 2^26)
    (hz : 0 ≤ z) (small : z < p*order) :
    corrected z p = clear order unitInv p z := by
  have inv : unitInv * order % p = 1 := by
    rcases size with rfl | rfl
    · exact unit62
    · exact unit26
  have bound : p*order < width := by rcases size with rfl | rfl <;> decide
  have dvd : p ∣ base := by rcases size with rfl | rfl <;> decide
  have hp : 0 < p := by omega
  have hn : (0:Int) < order := by decide
  have mask : (z % base * unitInv % base) % p = z*unitInv % p := by
    rw [Int.emod_emod_of_dvd _ dvd, Int.mul_emod, Int.emod_emod_of_dvd _ dvd, ← Int.mul_emod]
  have lt := Int.mul_lt_mul_of_pos_right (Int.emod_lt_of_pos (z*unitInv) hp) hn
  have pos := Int.mul_nonneg (Int.emod_nonneg (z*unitInv) (by omega : p ≠ 0)) (by omega : (0:Int) ≤ order)
  dsimp only [corrected,clear]
  rw [mask]
  exact shifted_eq (by omega) (clear_dvd _ inv)

theorem signed_eq (z p : Int) (size : p = 2^62 ∨ p = 2^26)
    (small : -(p*order) < z ∧ z < p*order) :
    signedCorrection z p = adjust order unitInv p z := by
  unfold signedCorrection adjust
  split <;> rw [corrected_eq _ _ size (by omega) (by omega)]

def Fits (s : State) :=
  (-(order:Int) ≤ s.f ∧ s.f ≤ order) ∧ (-(order:Int) ≤ s.g ∧ s.g ≤ order)

theorem fits_jump {s : State} (h : Fits s) (k : Nat) : Fits (jump s k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [jump,step]
    unfold Fits at *
    split
    · dsimp; omega
    · split <;> dsimp <;> omega

theorem fits_batch {s : State} (h : Fits s) (k : Nat) :
    Fits (batch order unitInv k s) := fits_jump h k

theorem fits_full {x : Nat} (hx : x < order) (r : Nat) : Fits (full x r) := by
  induction r with
  | zero => dsimp [Fits, full, start]; omega
  | succ r ih => exact fits_batch ih 62

theorem shift_product (z p : Int) (size : p = 2^62 ∨ p = 2^26)
    (hz : -(order:Int) ≤ z ∧ z ≤ order) :
    shifted (p*z) p = z := by
  have hp : 0 < p := by omega
  have bound : p*order < width := by rcases size with rfl | rfl <;> decide
  have lo := Int.mul_le_mul_of_nonneg_left hz.1 (Int.le_of_lt hp)
  have hi := Int.mul_le_mul_of_nonneg_left hz.2 (Int.le_of_lt hp)
  rw [Int.mul_neg] at lo
  rw [shifted_eq (by omega) (show p ∣ p*z from ⟨z,rfl⟩)]
  exact Int.ediv_eq_of_eq_mul_right (by omega) rfl

-- Apply the two rows to the input remainders and coefficients. The
-- products and their signed sums are still mathematical integers.
def execute (s a b : State) (k : Nat) : State :=
  ⟨a.delta,
    shifted (a.d*s.f + b.d*s.g) (2^k), shifted (a.e*s.f + b.e*s.g) (2^k),
    signedCorrection (a.d*s.d + b.d*s.e) (2^k), signedCorrection (a.e*s.d + b.e*s.e) (2^k)⟩

theorem batch_eq {x r : Nat} (hx : x < order) (k : Nat) (size : k = 62 ∨ k = 26) :
    let s := full x r
    execute s (jump {s with d := 1, e := 0} k) (jump {s with d := 0, e := 1} k) k =
      batch order unitInv k s := by
  let s := full x r
  have valid := full_valid x r
  have bound := jump_valid valid k
  have fits := fits_jump (fits_full hx r) k
  have power : (2:Int)^k = 2^62 ∨ (2:Int)^k = 2^26 := by
    rcases size with rfl | rfl <;> simp
  have m := columns s k
  have fg := matrix_shift s k valid.odd
  dsimp only [batch,execute]
  rw [m.da, fg.1, fg.2, ← m.first, ← m.second,
    shift_product _ _ power fits.1, shift_product _ _ power fits.2,
    signed_eq _ _ power bound.dBound, signed_eq _ _ power bound.eBound]

end Packed521.Scalar.Inversion.Wide
