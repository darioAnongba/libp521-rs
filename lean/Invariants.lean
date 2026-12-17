import Std
set_option exponentiation.threshold 1024

namespace Packed521

def order : Nat :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

-- transcript::reduce feeds two small values into a single-subtraction reducer.
theorem inputs_bounded (x : Nat) (h : x < 2^528) :
    x / 2^520 < 256 ∧ x % 2^520 < order ∧ 2^520 < order := by
  unfold order
  omega

theorem reduce_exact (x : Nat) :
    ((x / 2^520 * 2^520) % order + x % 2^520) % order = x % order := by
  rw [Nat.mod_add_mod, Nat.mul_comm, Nat.div_add_mod]

-- Model the first octet separately from the remaining 65 bytes.
theorem packed_header (high parity : Nat) (hx : high < 2) (hy : parity < 2) :
    let b := high + 128 * parity
    b < 256 ∧ b / 128 = parity ∧ b % 128 = high ∧ b % 128 < 2 := by
  dsimp
  omega

-- The group model assumes a homomorphism from scalars to generator multiples.
section
variable {S P : Type} [Add S] [Add P]
variable (base : S → P) (add : ∀ a b, base (a + b) = base a + base b)

include add in
theorem normal_child (d t : S) (parent : P) (h : base d = parent) :
    base (d + t) = parent + base t := by rw [add, h]

variable [Mul S] [SMul S P] (mul : ∀ e d, base (e * d) = e • base d)

include add mul in
theorem signature (k e d : S) :
    base (k + e * d) = base k + e • base d := by rw [add, mul]

include add mul in
theorem share (u v b e a d : S) :
    base (u + b*v + e*a*d) = base u + b • base v + (e*a) • base d := by
  rw [add, add, mul, mul]
end
end Packed521

namespace Packed521

-- If each share passed its equation, adding the responses gives the
-- sum of the checked right-hand sides, for any number of participants.
theorem combine {S P : Type} [Add S] [Add P] [Zero S] [Zero P]
    (base : S → P) (zero : base 0 = 0)
    (add : ∀ a b, base (a + b) = base a + base b)
    (rows : List (S × P)) (valid : ∀ row ∈ rows, base row.1 = row.2) :
    base (rows.foldr (fun row acc => row.1 + acc) 0) =
      rows.foldr (fun row acc => row.2 + acc) 0 := by
  induction rows with
  | nil => exact zero
  | cons row tail ih =>
    simp only [List.foldr_cons]
    rw [add, valid row (by simp), ih (fun r h => valid r (by simp [h]))]

end Packed521

namespace Packed521

-- Every successful with_tweaks step preserves the accumulated public key.
-- The check for an intermediate identity precedes the next iteration.
theorem tweak_step {S P : Type} [Add S] [Add P]
    (base : S → P) (add : ∀ a b, base (a + b) = base a + base b)
    (assoc : ∀ a b c : P, a + b + c = a + (b + c))
    (q₀ q : P) (t delta : S) (h : q = q₀ + base t) :
    q + base delta = q₀ + base (t + delta) := by
  rw [h, assoc, add]

-- Combine only after verifying every share under the final challenge.
theorem tweak_correction {S P : Type} [Add S] [Add P] [Mul S] [SMul S P]
    (base : S → P) (add : ∀ a b, base (a + b) = base a + base b)
    (mul : ∀ e t, base (e * t) = e • base t)
    (distrib : ∀ (e : S) (p q : P), e • (p + q) = e • p + e • q)
    (assoc : ∀ a b c : P, a + b + c = a + (b + c))
    (r q₀ : P) (z e t : S) (h : base z = r + e • q₀) :
    base (z + e*t) = r + e • (q₀ + base t) := by
  rw [add, mul, h, assoc, distrib]

end Packed521

namespace Packed521

-- batch::verify_with stores each (R, P, s, e) before sampling a.
structure Weighted (S P : Type) where
  r : P
  key : P
  s : S
  e : S
  a : S

-- Algebraic completeness for arbitrary fixed weights. This says nothing
-- about the probability of accepting a batch containing invalid signatures.
theorem batch_complete {S P : Type} [Add S] [Add P] [Zero S] [Zero P]
    [Mul S] [SMul S P] [Neg S]
    (base : S → P) (zero : base 0 = 0)
    (add : ∀ a b, base (a + b) = base a + base b)
    (mul : ∀ a s, base (a * s) = a • base s)
    (distrib : ∀ (a : S) (p q : P), a • (p + q) = a • p + a • q)
    (action : ∀ (a b : S) (p : P), a • (b • p) = (a*b) • p)
    (cancel : ∀ s : S, s + -s = 0)
    (rows : List (Weighted S P))
    (valid : ∀ w ∈ rows, base w.s = w.r + w.e • w.key) :
    let sum := rows.foldr (fun w z => w.a*w.s + z) 0
    let rhs := rows.foldr (fun w q => (w.a • w.r + (w.a*w.e) • w.key) + q) 0
    rhs + base (-sum) = 0 := by
  intro sum rhs
  have h : base sum = rhs := by
    unfold sum rhs
    induction rows with
    | nil => exact zero
    | cons w tail ih =>
      simp only [List.foldr_cons]
      rw [add, mul, valid w (by simp), distrib, action, ih (fun v h => valid v (by simp [h]))]
  rw [← h, ← add, cancel, zero]

end Packed521

namespace Packed521

-- The signature challenge uses the identical packed R before and after completion.
theorem adaptor_complete {S P : Type} [Add S] [Add P] [Sub P]
    (base : S → P) (add : ∀ a b, base (a + b) = base a + base b)
    (assoc : ∀ a b c : P, a + b + c = a + (b + c))
    (comm : ∀ a b : P, a + b = b + a)
    (cancel : ∀ a b : P, a - b + b = a)
    (r ep : P) (z t : S) (pre : base z = r - base t + ep) :
    base (z + t) = r + ep := by
  rw [add, pre, assoc, comm ep, ← assoc, cancel]

-- Canonical big-endian responses, including wraparound at the P-521 order.
theorem extract_after_adapt (z t : Nat) (hz : z < order) (ht : t < order) :
    ((z + t) % order + order - z) % order = t := by
  unfold order at *
  omega

end Packed521
