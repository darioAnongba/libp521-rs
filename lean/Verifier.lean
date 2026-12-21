import Generator
set_option exponentiation.threshold 1024

/- Scalar model of src/verifier.rs. Each table row starts at
   16^(row * width) P. As in Generator, assume correct group operations,
   table construction and conditional assignment. -/
namespace Verifier
open Generator

-- Evaluation starts at the highest column. The outermost step adds
-- the low digit to sixteen times the result from the higher columns.
def eval (d : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => d 0 + 16 * eval (fun i => d (i+1)) n

theorem append (d : Nat → Int) (a b : Nat) :
    eval d (a+b) = eval d a + 16^a * eval (fun i => d (a+i)) b := by
  induction a generalizing d with
  | zero => simp [eval]
  | succ a ih =>
    rw [Nat.succ_add, eval, ih, eval, Int.pow_succ]
    simp only [Nat.succ_add, Nat.add_succ]
    grind

-- A column scans one signed digit in each consecutive row.
def column (d : Nat → Int) (w : Nat) : Nat → Nat → Int
  | 0, _ => 0
  | r+1, i => column d w r i + 16^(r*w) * d (r*w+i)

theorem add_row (d : Nat → Int) (w r start n : Nat) :
    eval (fun i => column d w (r+1) (start+i)) n =
      eval (fun i => column d w r (start+i)) n +
      16^(r*w) * eval (fun i => d (r*w+(start+i))) n := by
  induction n generalizing start with
  | zero => simp [eval]
  | succ n ih =>
    simp only [eval, Nat.add_zero]
    have rest := ih (start+1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at rest
    rw [column, rest]
    grind

theorem transpose (d : Nat → Int) (w r : Nat) :
    eval (column d w r) w = eval d (r*w) := by
  induction r with
  | zero =>
    simp only [Nat.zero_mul, eval]
    induction w with
    | zero => rfl
    | succ w ih =>
      change eval (fun _ => 0) w = 0 at ih
      change eval (fun _ => 0) (w+1) = 0
      simp [eval, ih]
  | succ r ih =>
    have row := add_row d w r 0 w
    simp only [Nat.zero_add] at row
    rw [row, ih, Nat.succ_mul, append]

-- Same recentering as Generator.accum, one nibble per step. When
-- the high nibbles are zero the extra slot absorbs the last carry.
def recode (x c : Nat) : Nat → Int
  | 0 => select (digit (x%16+c))
  | i+1 => recode (x/16) (carry (x%16+c)) i

theorem recode_exact (n x c : Nat) (hx : x < 16^n) (hc : c ≤ 1) :
    eval (recode x c) (n+1) = (x : Int) + c := by
  induction n generalizing x c with
  | zero =>
    have h : x = 0 := by simp at hx; omega
    subst x
    have d : digit c = c := by unfold digit carry; omega
    simp [eval, recode, d, signed_lookup (c : Int) (by omega) (by omega)]
  | succ n ih =>
    have b := bounds (x%16+c) (by omega)
    rw [Nat.pow_succ] at hx
    change select (digit (x%16+c)) +
      16 * eval (recode (x/16) (carry (x%16+c))) (n+1) = _
    rw [signed_lookup _ b.2.1 (by omega), ih _ _ (by omega) b.1]
    unfold digit
    omega

theorem full (x : Nat) (h : x < 2^528) :
    eval (column (recode x 0) 7 19) 7 = x := by
  rw [transpose, recode_exact 132 x 0 h (by decide), Int.ofNat_zero, Int.add_zero]

theorem short (x : Nat) (h : x < 2^256) :
    eval (column (recode x 0) 5 13) 5 = x ∧
    eval (column (recode x 0) 65 1) 65 = x := by
  rw [transpose, transpose, recode_exact 64 x 0 h (by decide)]
  simp

-- Logical addresses only. Neither the selected sign nor the magnitude
-- changes which slots are visited.
def reads (w rows : Nat) (d : Nat → Int) :=
  (List.range w).reverse.flatMap fun i =>
    (List.range rows).flatMap fun j =>
      (scan (magnitude (d (j*w+i)))).map fun entry => (j, entry.1)

theorem same_reads (w rows : Nat) (d e : Nat → Int) :
    reads w rows d = reads w rows e := by
  simp [reads, scan, Function.comp_def]

end Verifier
