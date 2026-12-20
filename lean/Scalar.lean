import Invariants

/- Mathematical interpretation of the checks in verify/scalar.rs. The
   arithmetic harnesses supply symbolic Montgomery residues.
   Here the modulus is the same concrete n used by Wire.same_order. -/
namespace Packed521.Scalar
set_option exponentiation.threshold 2048

-- Nine little-endian 64-bit words on the 64-bit RustCrypto backend.
def radix : Nat := 2^576
def encode (x : Nat) := x * radix % order
def inverse : Nat :=
  0x101d0c9058c5d49e5c99c15be32440305bc1c0c06bdf1d2417d034c86210eb8702ce333ca9c7f07ec8807ada5b742c858cf30a7736c83e4bd8d3504188434cd7775
def decode (a : Nat) := a * inverse % order

-- Import factor and low-word cancellation constant used by crypto-bigint.
def r2 : Nat := radix * radix % order
def negInv : Nat := (radix * inverse - 1) / order % 2^64

theorem inverse_ok : radix * inverse % order = 1 := by decide

theorem decode_encode (x : Nat) : decode (encode x) = x % order := by
  unfold decode encode
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_mod_mod, inverse_ok, Nat.mul_one]

theorem encode_decode (a : Nat) : encode (decode a) = a % order := by
  unfold decode encode
  rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm inverse, ← Nat.mul_mod_mod,
      inverse_ok, Nat.mul_one]

theorem zero_exact (a : Nat) (ha : a < order) : decode a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have back := encode_decode a
    rw [h, Nat.mod_eq_of_lt ha] at back
    exact back.symm.trans (by simp [encode])
  · rintro rfl
    simp [decode]

-- No overflow in the independent u128 addition used by the harness.
theorem word_step (x y carry : Nat) (hx : x < 2^64) (hy : y < 2^64) (hc : carry ≤ 1) :
    let total := x + y + carry
    total < 2^128 ∧ total / 2^64 ≤ 1 ∧
      total % 2^64 + 2^64 * (total / 2^64) = total := by
  dsimp
  exact ⟨by omega, by omega, Nat.mod_add_div _ _⟩

-- Model the reference loop on pairs of little-endian words. Include
-- the final carry in the value, so that overflow cannot disappear.
abbrev Columns := List (UInt64 × UInt64)

def value (project : UInt64 × UInt64 → UInt64) : Columns → Nat
  | [] => 0
  | w :: rest => (project w).toNat + 2^64 * value project rest

def addWords : Columns → Nat → Nat
  | [], carry => carry
  | (x,y) :: rest, carry =>
    let t := x.toNat + y.toNat + carry
    t % 2^64 + 2^64 * addWords rest (t / 2^64)

theorem sum_exact (xs : Columns) (carry : Nat) (hc : carry ≤ 1) :
    addWords xs carry = value Prod.fst xs + value Prod.snd xs + carry := by
  induction xs generalizing carry with
  | nil => simp [addWords, value]
  | cons w rest ih =>
    obtain ⟨x,y⟩ := w
    have step := word_step x.toNat y.toNat carry x.toNat_lt y.toNat_lt hc
    simp only [addWords, value, ih _ step.2.1]
    omega

-- The most significant unequal limb determines the strict range check.
def smaller : Columns → Bool
  | [] => false
  | (x,y) :: rest =>
    if value Prod.fst rest = value Prod.snd rest then decide (x < y)
    else smaller rest

theorem compare_exact (xs : Columns) :
    smaller xs = true ↔ value Prod.fst xs < value Prod.snd xs := by
  induction xs with
  | nil => simp [smaller, value]
  | cons w rest ih =>
    obtain ⟨x,y⟩ := w
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    simp only [smaller, value]
    split
    · rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      omega
    · rw [ih]
      omega

-- Both possible sums a+b and c+n fit in the nine words.
theorem fits (a b : Nat) (ha : a < order) (hb : b ≤ order) : a + b < radix := by
  unfold order at *
  unfold radix
  omega

-- check_sum accepts exactly the canonical modular result.
def checkSum (a b c : Nat) := c < order ∧ (a + b = c ∨ a + b = c + order)

theorem exact_sum (a b c : Nat) (ha : a < order) (hb : b < order) :
    checkSum a b c ↔ c = (a + b) % order := by
  unfold checkSum
  unfold order at *
  omega

theorem add_decoded (a b c : Nat) (ha : a < order) (hb : b < order)
    (ok : checkSum a b c) : decode c = (decode a + decode b) % order := by
  rw [(exact_sum a b c ha hb).mp ok]
  unfold decode
  rw [Nat.mod_mul_mod, Nat.add_mul, Nat.mod_add_mod, Nat.add_mod_mod]

-- check_sum(b,c,a) is the postcondition for c = a-b. Negation is a=0.
theorem sub_decoded (a b c : Nat) (hb : b < order) (hc : c < order)
    (ok : checkSum b c a) : decode c = (decode a + order - decode b) % order := by
  rw [add_decoded b c a hb hc ok]
  have small : decode c < order := Nat.mod_lt _ (by decide)
  have bound : decode b < order := Nat.mod_lt _ (by decide)
  generalize decode b = x at *
  generalize decode c = y at *
  unfold order at *
  omega

end Packed521.Scalar

-- Lock the Rust harness's word order, modulus and representation to
-- the model with boundary examples generated independently of Rust.
open Packed521 Packed521.Scalar in
def main : IO Unit := do
  for (label, x) in [("order",order), ("one",encode 1), ("last",encode (order-1)),
                     ("bit520",encode (2^520)), ("r2",r2), ("inverse",inverse),
                     ("negInv",negInv)] do
    let words := (List.range 9).map fun i => toString ((x >>> (64*i)).toUInt64)
    IO.println (String.intercalate " " (label :: words))
