import Inversion

/- Relate the signed low-word decisions checked in verify/safegcd.rs to
   the full-integer batch in Inversion.lean. d,e may be a matrix column
   or the coefficients to which the matrix is applied. -/
namespace Packed521.Scalar.Inversion

structure Matches (p : Int) (a b : State) : Prop where
  delta : a.delta = b.delta
  f : ∃ i, a.f = b.f + i*p
  g : ∃ j, a.g = b.g + j*p
  d : a.d = b.d
  e : a.e = b.e

-- Wrapping the numerator before the shift can change the result by
-- a multiple of 2^63. All such differences are allowed here.
def perturbed (s : State) (error : Int) : State :=
  let t := step s
  { t with g := t.g + error * 2^63 }

def lowJump (s : State) (error : Nat → Int) : Nat → State
  | 0 => s
  | k+1 => perturbed (lowJump s error k) (error k)

theorem same_half {a b q p : Int} (h : a = b + q*(p*2)) :
    a/2 = b/2 + q*p := by
  rw [h, ← Int.mul_assoc, Int.add_mul_ediv_right _ _ (by decide)]

theorem step_matches {p : Int} {a b : State} (h : Matches (p*2) a b)
    (hp : p ∣ 2^63) (err : Int) : Matches p (perturbed a err) (step b) := by
  obtain ⟨delta,⟨i,hi⟩,⟨j,hj⟩,d,e⟩ := h
  obtain ⟨c,hc⟩ := hp
  have parity : a.g % 2 = b.g % 2 := by
    rw [hj, ← Int.mul_assoc, Int.add_mul_emod_self_right]
  unfold perturbed step
  rw [parity, delta, d, e]
  split
  · have half := same_half hj
    exact ⟨rfl, ⟨2*i, by dsimp; grind⟩, ⟨j+err*c, by dsimp; grind⟩, rfl, rfl⟩
  · split
    · have half := same_half (show a.g-a.f = b.g-b.f + (j-i)*(p*2) by grind)
      exact ⟨rfl, ⟨2*j, by dsimp; grind⟩, ⟨j-i+err*c, by dsimp; grind⟩, rfl, rfl⟩
    · have half := same_half (show a.g+a.f = b.g+b.f + (j+i)*(p*2) by grind)
      exact ⟨rfl, ⟨2*i, by dsimp; grind⟩, ⟨j+i+err*c, by dsimp; grind⟩, rfl, rfl⟩

-- Starting with 63 matching low bits, each step consumes at most one.
-- In either the 62- or 26-step batch all matrix decisions agree.
theorem batch_matches {a b : State} (h : Matches (2^63) a b)
    (err : Nat → Int) (k : Nat) (hk : k ≤ 62) :
    Matches (2^(63-k)) (lowJump a err k) (jump b k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have prev := ih (by omega)
    rw [show 63-k = 63-(k+1)+1 by omega, Int.pow_succ] at prev
    have dvd : (2 : Int)^(63-(k+1)) ∣ 2^63 := by
      refine ⟨2^(k+1),?_⟩
      rw [← Int.pow_add, Nat.sub_add_cancel (by omega)]
    exact step_matches prev dvd _

-- SignedInt::lowest masks the magnitude and then restores the sign.
def tail (x : Int) := if x < 0 then -((-x) % 2^63) else x % 2^63

theorem tail_matches (x : Int) : ∃ i, tail x = x + i*2^63 := by
  unfold tail
  split
  · exact ⟨(-x)/2^63, by omega⟩
  · exact ⟨-(x/2^63), by omega⟩

theorem decisions (s : State) (err : Nat → Int) (k : Nat) (hk : k ≤ 62) :
    let t := lowJump {s with f := tail s.f, g := tail s.g} err k
    t.delta = (jump s k).delta ∧ t.d = (jump s k).d ∧ t.e = (jump s k).e := by
  have h : Matches (2^63) {s with f := tail s.f, g := tail s.g} s :=
    ⟨rfl, tail_matches _, tail_matches _, rfl, rfl⟩
  have same := batch_matches h err k hk
  exact ⟨same.delta, same.d, same.e⟩

-- These are the input bounds used in the Rust jump_step harness.
-- A matrix column starts with entries in [0,1]. Delta starts at 1
-- for the first batch and carries over between batches.
def Bounds (s : State) (m d : Int) :=
  (-m ≤ s.d ∧ s.d ≤ m) ∧ (-m ≤ s.e ∧ s.e ≤ m) ∧ (-d ≤ s.delta ∧ s.delta ≤ d)

theorem jump_bounds {s : State} {d : Int} (h : Bounds s 1 d) (k : Nat) :
    Bounds (jump s k) (2^k) (d+2*k) := by
  induction k with
  | zero => simpa [jump] using h
  | succ k ih =>
    rw [jump, Int.pow_succ]
    unfold Bounds at *
    unfold step
    split
    · dsimp; omega
    · split <;> dsimp <;> omega

-- The two columns obtained from the identity act on an arbitrary pair
-- by a linear combination. Their branch decisions depend only on f,g,δ.
structure Applied (a b t : State) (u v : Int) : Prop where
  da : a.delta = t.delta
  db : b.delta = t.delta
  fa : a.f = t.f
  fb : b.f = t.f
  ga : a.g = t.g
  gb : b.g = t.g
  first : t.d = a.d*u + b.d*v
  second : t.e = a.e*u + b.e*v

theorem applied_step {a b t : State} {u v : Int} (h : Applied a b t u v) :
    Applied (step a) (step b) (step t) u v := by
  unfold step
  rw [h.da, h.db, h.fa, h.fb, h.ga, h.gb, h.first, h.second]
  split
  · constructor <;> dsimp <;> grind
  · split <;> constructor <;> dsimp <;> grind

theorem columns (s : State) (k : Nat) :
    Applied (jump {s with d := 1, e := 0} k) (jump {s with d := 0, e := 1} k)
      (jump s k) s.d s.e := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp [jump],by simp [jump]⟩
  | succ k ih => exact applied_step ih

-- For the pair (f,g), the shift following the matrix product is exact.
def Scaled (s : State) (p : Int) :=
  s.f % 2 = 1 ∧ s.d = p*s.f ∧ s.e = p*s.g

theorem scaled_step {s : State} {p : Int} (h : Scaled s p) :
    Scaled (step s) (p*2) := by
  obtain ⟨odd,hd,he⟩ := h
  unfold step Scaled
  split
  · have half : 2 * (s.g/2) = s.g := by omega
    exact ⟨odd, by dsimp; grind, by dsimp; grind⟩
  · split
    · have half : 2 * ((s.g-s.f)/2) = s.g-s.f := by omega
      exact ⟨by dsimp; omega, by dsimp; grind, by dsimp; grind⟩
    · have half : 2 * ((s.g+s.f)/2) = s.g+s.f := by omega
      exact ⟨odd, by dsimp; grind, by dsimp; grind⟩

theorem matrix_shift (s : State) (k : Nat) (odd : s.f % 2 = 1) :
    let a := jump {s with d := 1, e := 0} k
    let b := jump {s with d := 0, e := 1} k
    a.d*s.f + b.d*s.g = 2^k*(jump s k).f ∧
    a.e*s.f + b.e*s.g = 2^k*(jump s k).g := by
  let t := {s with d := s.f, e := s.g}
  have scaled : Scaled (jump t k) (2^k) := by
    induction k with
    | zero => simp [Scaled, jump, t, odd]
    | succ k ih =>
      rw [jump, Int.pow_succ]
      exact scaled_step ih
  have a := columns s k
  have b := columns t k
  have hf : (jump t k).f = (jump s k).f := b.fa.symm.trans a.fa
  have hg : (jump t k).g = (jump s k).g := b.ga.symm.trans a.ga
  obtain ⟨_,d,e⟩ := scaled
  rw [b.first, hf] at d
  rw [b.second, hg] at e
  exact ⟨d,e⟩

end Packed521.Scalar.Inversion
