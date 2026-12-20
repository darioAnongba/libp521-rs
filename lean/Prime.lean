import PrimeN
import Convergence
import Products
import Lean.Util.CollectAxioms

/- PrimeN is built from the pinned libp521 checkout. Its Lucas
   certificate is for the scalar order, distinct from the field prime. -/
namespace Packed521.Scalar.Inversion

theorem order_prime : Nat.Prime order := by
  have same : order = P521.Spec.n := by decide
  rw [same]
  exact P521.Spec.prime_n

theorem nonzero_inverse (x : Nat) (hx : x < order) (nz : x ≠ 0) :
    ∃ y, invert x = some y ∧ y < order ∧ Montgomery.multiply x y = encode 1 := by
  have coprime := order_prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero nz) hx)
  exact Convergence.succeeds x hx nz coprime.gcd_eq_one

-- Total specification for every canonical raw input, including zero.
theorem inverse_spec (x : Nat) (hx : x < order) :
    (x = 0 ∧ Products.invertWords x = none) ∨
    (x ≠ 0 ∧ ∃ y, Products.invertWords x = some y ∧ y < order ∧
      Montgomery.multiply x y = encode 1) := by
  rw [Products.invert_eq hx]
  by_cases nz : x = 0
  · exact .inl ⟨nz, nz ▸ invert_zero⟩
  · exact .inr ⟨nz, nonzero_inverse x hx nz⟩

#print axioms order_prime
#print axioms inverse_spec

-- Reject additional assumptions in the entire transitive proof,
-- including unchecked computations in an upstream certificate.
run_cmd do
  for name in [``order_prime, ``inverse_spec] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end Packed521.Scalar.Inversion
