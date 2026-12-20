import Montgomery

/- Scalar inversion in crypto-bigint 0.7.12, modular/safegcd.rs.
   A full-integer model of the constant-time half-delta steps. Within a
   batch, apply the two matrix rows directly to d and e, deferring their
   common division by 2^k. Use exact signed f and g for parity decisions. -/
namespace Packed521.Scalar.Inversion
set_option exponentiation.threshold 2048

structure State where
  delta : Int
  f : Int
  g : Int
  d : Int
  e : Int

def step (s : State) : State :=
  if s.g % 2 = 0 then
    ⟨2+s.delta, s.f, s.g/2, 2*s.d, s.e⟩
  else if 0 < s.delta then
    ⟨2-s.delta, s.g, (s.g-s.f)/2, 2*s.e, s.e-s.d⟩
  else
    ⟨2+s.delta, s.f, (s.g+s.f)/2, 2*s.d, s.e+s.d⟩

def jump (s : State) : Nat → State
  | 0 => s
  | k+1 => step (jump s k)

-- d*x ≡ f*scale and e*x ≡ g*scale modulo n. The initial scale is R².
def Link (n x scale f d : Int) := ∃ q, d*x = f*scale + q*n

structure Valid (n x scale limit : Int) (s : State) : Prop where
  odd : s.f % 2 = 1
  first : Link n x scale s.f s.d
  second : Link n x scale s.g s.e
  dBound : -limit < s.d ∧ s.d < limit
  eBound : -limit < s.e ∧ s.e < limit

theorem step_valid {n x scale limit : Int} {s : State} (h : Valid n x scale limit s) :
    Valid n x (2*scale) (2*limit) (step s) := by
  obtain ⟨odd, ⟨p, hp⟩, ⟨q, hq⟩, hd, he⟩ := h
  unfold step
  split
  · have half : 2 * (s.g/2) = s.g := by omega
    exact ⟨odd, ⟨2*p, by grind⟩, ⟨q, by grind⟩, by dsimp; omega, by dsimp; omega⟩
  · split
    · have half : 2 * ((s.g-s.f)/2) = s.g-s.f := by omega
      exact ⟨by dsimp; omega, ⟨2*q, by grind⟩, ⟨q-p, by grind⟩, by dsimp; omega, by dsimp; omega⟩
    · have half : 2 * ((s.g+s.f)/2) = s.g+s.f := by omega
      exact ⟨odd, ⟨2*p, by grind⟩, ⟨q+p, by grind⟩, by dsimp; omega, by dsimp; omega⟩

theorem jump_valid {n x scale : Int} {s : State} (h : Valid n x scale n s) (k : Nat) :
    Valid n x (2^k*scale) (2^k*n) (jump s k) := by
  induction k with
  | zero => simpa [jump] using h
  | succ k ih =>
    rw [jump, Int.pow_succ, Int.mul_comm _ 2, Int.mul_assoc, Int.mul_assoc]
    exact step_valid ih

-- Clear the low k bits of the magnitude before shifting. The backend
-- uses the low word of the modulus inverse, masked to k bits.
def clear (n mi p z : Int) := (z - z*mi % p * n) / p
def adjust (n mi p z : Int) :=
  if z < 0 then -clear n mi p (-z) else clear n mi p z

theorem clear_dvd {n mi p : Int} (z : Int) (inv : mi*n % p = 1) :
    p ∣ (z - z*mi % p * n) := by
  have unit := Int.emod_add_mul_ediv (mi*n) p
  rw [inv] at unit
  have split := Int.emod_add_mul_ediv (z*mi) p
  exact ⟨z*mi/p*n - z*(mi*n/p), by grind⟩

theorem clear_ok {n mi p z : Int} (hn : 0 < n) (hp : 0 < p)
    (inv : mi*n % p = 1) (hz : 0 ≤ z) (small : z < p*n) :
    (∃ c, p * clear n mi p z = z + c*n) ∧
    -n < clear n mi p z ∧ clear n mi p z < n := by
  have exactDiv := clear_dvd z inv
  have eq := Int.mul_ediv_cancel' exactDiv
  unfold clear
  have lt := Int.mul_lt_mul_of_pos_right (Int.emod_lt_of_pos (z*mi) hp) hn
  have pos := Int.mul_nonneg (Int.emod_nonneg (z*mi) (by omega : p ≠ 0)) (by omega : 0 ≤ n)
  refine ⟨⟨-(z*mi % p), by grind⟩, (Int.mul_lt_mul_left hp).mp ?_, (Int.mul_lt_mul_left hp).mp ?_⟩
  · rw [Int.mul_neg]; omega
  · omega

theorem adjust_ok {n mi p z : Int} (hn : 0 < n) (hp : 0 < p)
    (inv : mi*n % p = 1) (hz : -(p*n) < z ∧ z < p*n) :
    (∃ c, p * adjust n mi p z = z + c*n) ∧
    -n < adjust n mi p z ∧ adjust n mi p z < n := by
  unfold adjust
  split
  · obtain ⟨⟨c, hc⟩, lo, hi⟩ := clear_ok (z := -z) hn hp inv (by omega) (by omega)
    exact ⟨⟨-c, by grind⟩, by omega, by omega⟩
  · exact clear_ok hn hp inv (by omega) hz.2

-- Cancel the common power of two using the same modulus inverse.
theorem unscale {n mi p x scale f d : Int} (inv : mi*n % p = 1)
    (h : Link n x (p*scale) f d) (ha : ∃ c, p * adjust n mi p d = d + c*n) :
    Link n x scale f (adjust n mi p d) := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨c,hc⟩ := ha
  have unit := Int.emod_add_mul_ediv (mi*n) p
  rw [inv] at unit
  let t := adjust n mi p d * x - f*scale
  have eq : p*t = (q+c*x)*n := by unfold t; grind
  have rel : t = (mi*t - (mi*n/p)*(q+c*x))*n := by grind
  exact ⟨mi*t - (mi*n/p)*(q+c*x), by unfold t at *; grind⟩

def batch (n mi : Int) (k : Nat) (s : State) :=
  let t := jump s k
  { t with d := adjust n mi (2^k) t.d, e := adjust n mi (2^k) t.e }

theorem batch_valid {n mi x scale : Int} {k : Nat} {s : State}
    (hn : 0 < n) (inv : mi*n % 2^k = 1) (h : Valid n x scale n s) :
    Valid n x scale n (batch n mi k s) := by
  have hk : (0 : Int) < 2^k := Int.pow_pos (by decide)
  have t := jump_valid h k
  obtain ⟨hd,bd⟩ := adjust_ok hn hk inv t.dBound
  obtain ⟨he,be⟩ := adjust_ok hn hk inv t.eBound
  exact ⟨t.odd, unscale inv t.first hd, unscale inv t.second he, bd, be⟩

-- The loop budget uses the 576-bit storage width even for zero input.
def steps := (45907 * 576 + 30179) / 19929
def unitInv : Int := ↑(Montgomery.B - negInv)
theorem schedule : steps = 1328 ∧ steps / 62 = 21 ∧ steps % 62 = 26 := by decide
theorem unit62 : unitInv * order % 2^62 = 1 := by decide
theorem unit26 : unitInv * order % 2^26 = 1 := by decide

def start (x : Nat) : State := ⟨1, order, x, 0, r2⟩

def full (x : Nat) : Nat → State
  | 0 => start x
  | k+1 => batch order unitInv 62 (full x k)

theorem full_valid (x k : Nat) : Valid order x r2 order (full x k) := by
  induction k with
  | zero =>
    exact ⟨by dsimp [full, start]; decide,
      ⟨-(r2 : Int), by simp [full, start, Int.mul_neg, Int.mul_comm, Int.add_right_neg]⟩,
      ⟨0, by simp [full, start, Int.mul_comm]⟩,
      by dsimp [full, start]; decide, by dsimp [full, start]; decide⟩
  | succ k ih => exact batch_valid (by decide) unit62 ih

def run (x : Nat) := batch order unitInv (steps % 62) (full x (steps / 62))

theorem run_valid (x : Nat) : Valid order x r2 order (run x) := by
  unfold run
  rw [schedule.2.2]
  exact batch_valid (by decide) unit26 (full_valid x _)

-- Final sign correction, including the zero magnitude case.
def norm (n z : Int) := if z < 0 then n+z else z

theorem norm_ok {n z : Int} (h : -n < z ∧ z < n) :
    0 ≤ norm n z ∧ norm n z < n ∧ ∃ k, norm n z = z + k*n := by
  unfold norm
  split
  · exact ⟨by omega, by omega, 1, by grind⟩
  · exact ⟨by omega, by omega, 0, by grind⟩

def finish (n x : Int) (s : State) : Option Nat :=
  if x ≠ 0 ∧ (s.f = 1 ∨ s.f = -1) then
    some (norm n (if s.f < 0 then -s.d else s.d)).toNat
  else none

theorem finish_ok {n x scale : Int} {s : State} {y : Nat}
    (h : Valid n x scale n s) (ok : finish n x s = some y) :
    x ≠ 0 ∧ (y : Int) < n ∧ ∃ q, x*y = scale + q*n := by
  unfold finish at ok
  split at ok
  next ha =>
    have hd := h.dBound
    obtain ⟨q,hq⟩ := h.first
    have bounds : -n < (if s.f < 0 then -s.d else s.d) ∧
        (if s.f < 0 then -s.d else s.d) < n := by split <;> omega
    obtain ⟨pos,lt,c,eq⟩ := norm_ok bounds
    cases Option.some.inj ok
    rw [Int.toNat_of_nonneg pos]
    refine ⟨ha.1,lt,?_⟩
    rcases ha.2 with hf | hf
    · exact ⟨q+x*c, by grind⟩
    · exact ⟨-q+x*c, by grind⟩
  next => contradiction

def invert (x : Nat) : Option Nat := finish order x (run x)

theorem invert_zero : invert 0 = none := by simp [invert, finish]

-- Partial correctness is independent of the convergence bound. A successful
-- exit certifies an inverse even without assuming that the order is prime.
theorem invert_ok {x y : Nat} (ok : invert x = some y) :
    x ≠ 0 ∧ y < order ∧ x*y % order = r2 := by
  obtain ⟨nz,lt,q,eq⟩ := finish_ok (run_valid x) ok
  refine ⟨by omega, by omega, ?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_mul, eq, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (by decide) (by decide)

theorem inverse_product {x y : Nat} (hx : x < order) (ok : invert x = some y) :
    Montgomery.multiply x y = encode 1 := by
  obtain ⟨_,hy,eq⟩ := invert_ok ok
  rw [Montgomery.multiply_eq x y (Nat.lt_trans hx (by decide)) hy]
  have reduced : decode (x*y) = decode r2 := by
    unfold decode
    rw [← Nat.mod_mul_mod, eq]
  rw [reduced]
  change decode (encode radix) = encode 1
  rw [decode_encode, encode, Nat.one_mul]

-- Every common divisor after a step already divided both inputs.
-- This direction suffices for success once g reaches zero.
theorem step_divides {s : State} {c : Int} (odd : s.f % 2 = 1)
    (hd : c ∣ (step s).f ∧ c ∣ (step s).g) : c ∣ s.f ∧ c ∣ s.g := by
  unfold step at hd
  split at hd
  · have half : 2 * (s.g/2) = s.g := by omega
    exact ⟨hd.1, half ▸ Int.dvd_mul_of_dvd_right (b := 2) hd.2⟩
  · split at hd
    · have eq : s.g - 2*((s.g-s.f)/2) = s.f := by omega
      exact ⟨eq ▸ Int.dvd_sub hd.1 (Int.dvd_mul_of_dvd_right (b := 2) hd.2), hd.1⟩
    · have eq : 2*((s.g+s.f)/2) - s.f = s.g := by omega
      exact ⟨hd.1, eq ▸ Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := 2) hd.2) hd.1⟩

theorem jump_divides {s : State} {n x scale c : Int} (h : Valid n x scale n s) (k : Nat)
    (hd : c ∣ (jump s k).f ∧ c ∣ (jump s k).g) : c ∣ s.f ∧ c ∣ s.g := by
  induction k with
  | zero => exact hd
  | succ k ih => exact ih (step_divides (jump_valid h k).odd hd)

theorem batch_divides {s : State} {n x scale c : Int} (h : Valid n x scale n s)
    (mi : Int) (k : Nat) (hd : c ∣ (batch n mi k s).f ∧ c ∣ (batch n mi k s).g) :
    c ∣ s.f ∧ c ∣ s.g := jump_divides h k hd

theorem full_divides (x k : Nat) (c : Int)
    (hd : c ∣ (full x k).f ∧ c ∣ (full x k).g) : c ∣ (order : Int) ∧ c ∣ (x : Int) := by
  induction k with
  | zero => exact hd
  | succ k ih => exact ih (batch_divides (full_valid x k) unitInv 62 hd)

theorem converged {x : Nat} (nz : x ≠ 0) (coprime : Nat.gcd order x = 1)
    (done : (run x).g = 0) : ∃ y, invert x = some y := by
  have h : (run x).f ∣ (run x).f ∧ (run x).f ∣ (run x).g :=
    ⟨Int.dvd_refl _, by rw [done]; exact Int.dvd_zero _⟩
  have common := full_divides x (steps/62) (run x).f
    (batch_divides (full_valid x (steps/62)) unitInv (steps%62) h)
  have dvd : (run x).f.natAbs ∣ Nat.gcd order x :=
    Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr common.1) (Int.natAbs_dvd_natAbs.mpr common.2)
  rw [coprime] at dvd
  have unit := Int.natAbs_eq_iff.mp (Nat.eq_one_of_dvd_one dvd)
  unfold invert finish
  split
  · exact ⟨_, rfl⟩
  · rename_i reject
    exact False.elim (reject ⟨by omega, unit⟩)

end Packed521.Scalar.Inversion
