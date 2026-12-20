import Inversion

/- Convergence certificate for the half-delta steps in Inversion.lean.
   At delta = 1, r even steps followed by an odd step bring delta to
   1 - 2r. Exactly r more steps return it to 1. Bound the complete
   return map by a symmetric polygon, with no rounding of its facets. -/
namespace Packed521.Scalar.Inversion.Convergence

-- These eight linear forms, together with their negatives, define
-- the certificate. The coefficients can be checked independently of
-- how they were found. The first pair ensures |g| ≤ l.
def Side (x y l : Int) :=
  y ≤ l ∧ 38*(y-x) ≤ 57*l ∧ 11*y-36*x ≤ 57*l ∧
  -33*x-11*y ≤ 57*l ∧ -29*x-24*y ≤ 57*l ∧ -22*x-33*y ≤ 57*l ∧
  19*x-54*y ≤ 57*l ∧ 33*x-50*y ≤ 57*l

def Fits (x y l : Int) := Side x y l ∧ Side (-x) (-y) l

def Between (a b z : Int) := (a ≤ z ∧ z ≤ b) ∨ (b ≤ z ∧ z ≤ a)

-- Put P = 2^r, y = P*u and z = P*v, where (u,v) is the returned
-- pair. The return equation is 2*z+x = m*u with 1 ≤ m < 2P.
-- Prove contraction by (25/33)^(2r+1) after clearing denominators.
theorem short0 (x y z l : Int) (h : Fits x y l) (e : 2*z+x = y) :
    Fits (33*y) (33*z) (25*l) := by
  unfold Fits Side at *
  grind -ring (splits := 36)

theorem short1 (x y z l : Int) (h : Fits x y l) (e : Between y (3*y) (2*(2*z+x))) :
    Fits (33^3*y) (33^3*z) (25^3*2*l) := by
  unfold Fits Side Between at *
  grind -ring (splits := 36)

theorem short2 (x y z l : Int) (h : Fits x y l) (e : Between y (7*y) (4*(2*z+x))) :
    Fits (33^5*y) (33^5*z) (25^5*4*l) := by
  unfold Fits Side Between at *
  grind -ring (splits := 36)

theorem longer (x y z l : Int) (h : Fits x y l) (e : Between 0 (2*y) (2*z+x)) :
    Fits (33^7*y) (33^7*z) (25^7*8*l) := by
  unfold Fits Side Between at *
  grind -ring (splits := 36)

theorem scale {a : Int} (ha : 0 < a) (x y l : Int) :
    Fits (a*x) (a*y) (a*l) ↔ Fits x y l := by
  simp only [Fits, Side, ← Int.mul_neg, Int.mul_sub 38,
    Int.mul_left_comm 38 a, Int.mul_left_comm 11 a, Int.mul_left_comm 36 a,
    Int.mul_left_comm (-33) a, Int.mul_left_comm (-29) a, Int.mul_left_comm 24 a,
    Int.mul_left_comm (-22) a, Int.mul_left_comm 33 a, Int.mul_left_comm 19 a,
    Int.mul_left_comm 54 a, Int.mul_left_comm 50 a, Int.mul_left_comm 57 a,
    ← Int.mul_sub a, Int.mul_le_mul_left ha]

-- Extending a block by one even step and one return step costs
-- two more powers of 33/25, covered by the extra factor of two.
theorem relax {x y l : Int} (h : Fits x y l) :
    Fits (33^2*x) (33^2*y) (25^2*2*l) := by
  unfold Fits Side at *
  grind -ring (splits := 36)

theorem window (m p u : Int) (lo : 1 ≤ m) (hi : m < 2*p) :
    Between u ((2*p-1)*u) (m*u) ∧ Between 0 (2*(p*u)) (m*u) := by
  by_cases sign : 0 ≤ u
  · have a := Int.mul_le_mul_of_nonneg_right lo sign
    have b := Int.mul_le_mul_of_nonneg_right (show m ≤ 2*p-1 by omega) sign
    exact ⟨.inl (by grind), .inl (by grind)⟩
  · have a := Int.mul_le_mul_of_nonneg_right lo (show 0 ≤ -u by omega)
    have b := Int.mul_le_mul_of_nonneg_right (show m ≤ 2*p-1 by omega) (show 0 ≤ -u by omega)
    exact ⟨.inr (by grind), .inr (by grind)⟩

def span (r : Nat) := 2*r+1

theorem uniform {x y z l : Int} (h : Fits x y l) (e : Between 0 (2*y) (2*z+x))
    (r : Nat) (large : 3 ≤ r) :
    Fits (33^span r*y) (33^span r*z) (25^span r * 2^r * l) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases small : r = 2
    · subst r; exact longer x y z l h e
    have prev := relax (ih (by omega))
    rw [show span (r+1) = 2 + span r by unfold span; omega,
        Int.pow_add, Int.pow_add, Int.pow_succ' 2]
    rw [Int.mul_assoc (33^2), Int.mul_assoc (33^2),
      show (25:Int)^2 * 25^span r * (2*2^r)*l = 25^2*2*(25^span r*2^r*l) by ac_rfl]
    exact prev

-- The intermediate odd choices contribute an integer m in [1,2P).
-- For r ≥ 3 their entire interval fits the uniform bound.
theorem contract (r : Nat) (x u v l m : Int) (h : Fits x (2^r*u) l)
    (lo : 1 ≤ m) (hi : m < 2*2^r) (eq : 2*(2^r*v)+x = m*u) :
    Fits (33^span r*u) (33^span r*v) (25^span r*l) := by
  have p : (0 : Int) < 2^r := Int.pow_pos (by decide)
  apply (scale p _ _ _).mp
  rw [Int.mul_left_comm _ (33^span r), Int.mul_left_comm _ (33^span r),
      Int.mul_left_comm _ (25^span r), ← Int.mul_assoc (25^span r)]
  obtain ⟨tight,wide⟩ := window m (2^r) u lo hi
  rw [← eq] at tight wide
  by_cases large : 3 ≤ r
  · exact uniform h wide r large
  have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact short0 _ _ _ _ h (by unfold Between at tight; omega)
  · exact short1 _ _ _ _ h (by unfold Between at *; omega)
  · exact short2 _ _ _ _ h (by unfold Between at *; omega)

theorem split_twos (g : Int) (h : g ≠ 0) :
    ∃ (r : Nat) (u : Int), g = 2^r*u ∧ u % 2 = 1 := by
  by_cases even : g%2 = 0
  · obtain ⟨r,u,eq,odd⟩ := split_twos (g/2) (by omega)
    refine ⟨r+1,u,?_,odd⟩
    rw [Int.pow_succ', Int.mul_assoc, ← eq]
    omega
  exact ⟨0,g,by simp,by omega⟩
termination_by g.natAbs
decreasing_by omega

theorem jump_add (s : State) (n m : Nat) :
    jump s (n+m) = jump (jump s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, jump, ih, jump]

theorem evens (s : State) (r : Nat) (u : Int) (hd : s.delta = 1) (hg : s.g = 2^r*u) :
    (jump s r).delta = 1 + 2*r ∧ (jump s r).f = s.f ∧ (jump s r).g = u := by
  induction r generalizing u with
  | zero => simp_all [jump]
  | succ r ih =>
    rw [Int.pow_succ, Int.mul_assoc] at hg
    obtain ⟨d,f,g⟩ := ih (2*u) hg
    rw [jump]
    simp only [step, g, Int.mul_emod_right, ↓reduceIte]
    dsimp
    omega

theorem negative_step (s : State) (hd : s.delta < 0) (hf : s.f % 2 = 1) :
    (step s).delta = s.delta+2 ∧ (step s).f = s.f ∧
    ∃ e : Int, 0 ≤ e ∧ e ≤ 1 ∧ 2*(step s).g = s.g + e*s.f := by
  unfold step
  split
  · exact ⟨by dsimp; omega, rfl, 0, by decide, by decide, by dsimp; omega⟩
  · split
    · omega
    · exact ⟨by dsimp; omega, rfl, 1, by decide, by decide, by dsimp; omega⟩

theorem return_steps (s : State) (r : Nat) (hd : s.delta = 1-2*(r:Int)) (hf : s.f%2 = 1) :
    (jump s r).delta = 1 ∧ (jump s r).f = s.f ∧
    ∃ j : Int, 0 ≤ j ∧ j < 2^r ∧ 2^r*(jump s r).g = s.g + j*s.f := by
  induction r generalizing s with
  | zero => exact ⟨by rw [jump]; omega, rfl, 0, by decide, by decide, by simp [jump]⟩
  | succ r ih =>
    obtain ⟨d,f,e,lo,hi,eq⟩ := negative_step s (by omega) hf
    obtain ⟨d',f',j,lj,hj,rel⟩ := ih (step s) (by omega) (by rwa [f])
    rw [Int.pow_succ', Nat.add_comm r 1, jump_add, show jump s 1 = step s from rfl]
    exact ⟨d', f'.trans f, 2*j+e, by omega, by omega, by grind⟩

theorem block (s : State) (r : Nat) (u : Int) (hd : s.delta = 1) (hf : s.f%2 = 1)
    (hg : s.g = 2^r*u) (hu : u%2 = 1) :
    let t := jump s (span r)
    t.delta = 1 ∧ t.f = u ∧
    ∃ m : Int, 1 ≤ m ∧ m < 2*2^r ∧ 2*(2^r*t.g)+s.f = m*u := by
  let a := jump s r
  obtain ⟨d,f,g⟩ := evens s r u hd hg
  have swap : step a = ⟨2-a.delta, u, (u-s.f)/2, 2*a.e, a.e-a.d⟩ := by
    unfold step a
    rw [f,g,hu,d]
    simp [show 0 < 1+2*(r:Int) by omega]
  have df : (step a).delta = 1-2*(r:Int) := by rw [swap];dsimp [a]; omega
  have ff : (step a).f = u := by rw [swap]
  obtain ⟨d',f',j,lo,hi,eq⟩ := return_steps (step a) r df (by rwa [ff])
  have half : 2*(step a).g = u-s.f := by rw [swap];dsimp; omega
  rw [show span r = (r+1)+r by unfold span; omega, jump_add, jump]
  exact ⟨d',f'.trans ff,2*j+1,by omega,by omega,by rw [eq,ff];grind⟩

-- A zero g is absorbing. A partial block with nonzero g cannot use
-- up the remaining budget, since 2^r divides the starting g.
theorem stays_zero (s : State) (h : s.g = 0) (k : Nat) : (jump s k).g = 0 := by
  induction k with
  | zero => exact h
  | succ k ih => simp [jump,step,ih]

theorem powers {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) {n : Nat} : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left h (Int.pow_nonneg (by omega)))

theorem two_budget (k r : Nat) (hk : k ≤ 2*r) :
    (33:Int)^k ≤ 25^k * 2^r := by
  have both : (33:Int)^(2*r) ≤ 25^(2*r)*2^r := by
    rw [Int.pow_mul, Int.pow_mul, ← Int.mul_pow]
    exact powers (by decide) (by decide)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  rw [hd,Int.pow_add,Int.pow_add] at both
  have cm : (25:Int)^d ≤ 33^d := powers (by decide) (by decide)
  have mul := Int.mul_le_mul_of_nonneg_left cm (show (0:Int) ≤ 25^k*2^r by
    exact Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by decide)))
  apply (Int.mul_le_mul_right (show (0:Int) < 33^d from Int.pow_pos (by decide))).mp
  grind

-- The polygon bounds w*(f,g) by l. On each return, multiplying w
-- by 33^span and l by 25^span preserves the remaining budget.
theorem enough (k : Nat) (s : State) (w l : Int)
    (hd : s.delta = 1) (hf : s.f%2 = 1) (pw : 0 < w)
    (h : Fits (w*s.f) (w*s.g) l) (budget : 25^k*l < 33^k*w) :
    (jump s k).g = 0 := by
  induction k using Nat.strongRecOn generalizing s w l with
  | ind k ih =>
    by_cases zero : s.g = 0
    · exact stays_zero s zero k
    obtain ⟨r,u,hg,hu⟩ := split_twos s.g zero
    have pr : (0:Int) < 2^r := Int.pow_pos (by decide)
    have size : 2^r*w ≤ l := by
      have a := h.1.1
      have b := h.2.1
      rw [hg, Int.mul_left_comm, ← Int.mul_assoc] at a b
      have pos := Int.mul_pos pr pw
      by_cases sign : 0 < u
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) (Int.le_of_lt pos)
        omega
      · have := Int.mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) (Int.le_of_lt pos)
        omega
    have time : span r ≤ k := by
      apply Classical.byContradiction; intro stop
      have a := Int.mul_le_mul_of_nonneg_right
        (two_budget k r (by unfold span at stop; omega)) (Int.le_of_lt pw)
      rw [Int.mul_assoc] at a
      have b := Int.mul_le_mul_of_nonneg_left size (show (0:Int) ≤ 25^k from
        Int.pow_nonneg (by decide))
      omega
    obtain ⟨d,f,m,lo,hi,eq⟩ := block s r u hd hf hg hu
    let t := jump s (span r)
    have next := contract r (w*s.f) (w*u) (w*t.g) l m
      (by rw [hg, Int.mul_left_comm w] at h; exact h) lo hi
      (by change 2*(2^r*t.g)+s.f = m*u at eq; grind)
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← f] at next
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le time
    have smaller : j < k := by unfold span at hj; omega
    rw [hj, jump_add]
    apply ih j smaller t _ _ d (by rw [f]; exact hu) (Int.mul_pos (Int.pow_pos (by decide)) pw) next
    rw [hj, Nat.add_comm, Int.pow_add, Int.pow_add, Int.mul_assoc, Int.mul_assoc] at budget
    exact budget

-- The batch correction changes only the coefficients d and e.
def Same (s t : State) := s.delta = t.delta ∧ s.f = t.f ∧ s.g = t.g

theorem same_jump {s t : State} (h : Same s t) (k : Nat) :
    Same (jump s k) (jump t k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    unfold Same at *
    rw [jump, jump, step, step, ih.1, ih.2.1, ih.2.2]
    split
    · exact ⟨rfl, rfl,rfl⟩
    · split <;> exact ⟨rfl, rfl,rfl⟩

theorem same_batch {s t : State} (h : Same s t) (k : Nat) :
    Same (batch order unitInv k s) (jump t k) := same_jump h k

theorem same_full (x r : Nat) : Same (full x r) (jump (start x) (62*r)) := by
  induction r with
  | zero => exact ⟨rfl, rfl,rfl⟩
  | succ r ih =>
    rw [Nat.mul_succ, jump_add, full]
    exact same_batch ih 62

theorem same_run (x : Nat) : Same (run x) (jump (start x) steps) := by
  have h := same_batch (same_full x (steps/62)) (steps%62)
  rw [← jump_add, Nat.div_add_mod] at h
  exact h

set_option exponentiation.threshold 2048 in
theorem budget : (25:Int)^steps * (2*order) < (33:Int)^steps * 1 := by decide

theorem converges (x : Nat) (hx : x < order) : (run x).g = 0 := by
  rw [(same_run x).2.2]
  apply enough steps (start x) 1 (2*order) rfl _ (by decide) _ budget
  · dsimp [start]; decide
  · simp only [start, Int.one_mul, Fits, Side]
    omega

theorem succeeds (x : Nat) (hx : x < order) (nz : x ≠ 0) (coprime : Nat.gcd order x = 1) :
    ∃ y, invert x = some y ∧ y < order ∧ Montgomery.multiply x y = encode 1 := by
  obtain ⟨y,hy⟩ := converged nz coprime (converges x hx)
  exact ⟨y,hy,(invert_ok hy).2.1,inverse_product hx hy⟩

end Packed521.Scalar.Inversion.Convergence
