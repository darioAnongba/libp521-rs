import Wire

/- Hashstone draft 4 only. The backend contract below concerns verification
   of public data. It does not model execution time or signing. -/
open P521 P521.Spec
namespace Fastp
set_option exponentiation.threshold 2048

-- The caller passes the SEC1 tag parity and the remaining 66 bytes to
-- decompression. Model that operation by the pinned field/curve predicate.
def decode (raw : Bytes) : Option J :=
  match raw.toList with
  | [] => none
  | b :: xs =>
    if xs.length = 65 ∧ b &&& 0x7e = 0 then
      liftX ((b &&& 1) :: xs).toArray ((2 + b.toNat / 128) % 2)
    else none

theorem decode_exact (raw : Bytes) : decode raw = unpack raw := by
  rw [← (show raw.toList.toArray = raw from Array.toArray_toList)]
  generalize raw.toList = bs
  cases bs with
  | nil => simp [decode, unpack]
  | cons b xs =>
    by_cases size : xs.length = 65
    · have bound := num_tail_bound xs
      rw [size] at bound
      have byte := b.toNat_lt
      have tag : (2 + b.toNat / 128) % 2 =
          num (b :: xs).toArray / 2^527 := by
        rw [num_cons, size]
        omega
      simp only [decode, unpack, List.size_toArray,
        List.length_cons, size, true_and, ite_true]
      split
      · rename_i ok
        have x : num (b :: xs).toArray % 2^527 = num ((b &&& 1) :: xs).toArray := by
          rw [num_cons, num_cons, size]
          have eq : (b &&& 1).toNat = b.toNat % 128 := by
            rcases (Wire.accepted_headers b).mp ok with rfl | rfl | rfl | rfl <;> decide
          rw [eq]
          omega
        rw [tag, x, ← (show ((b &&& 1) :: xs).toArray.size = 66 by simp [size]),
          Triple.be_num]
      · rename_i bad
        have high : 2 ≤ b.toNat % 128 := by
          apply Classical.byContradiction
          intro low
          apply bad
          apply (Wire.accepted_headers b).mpr
          have h : b.toNat = 0 ∨ b.toNat = 1 ∨ b.toNat = 128 ∨ b.toNat = 129 := by omega
          exact h.imp UInt8.toNat_inj.mp (fun h => h.imp UInt8.toNat_inj.mp
            (fun h => h.imp UInt8.toNat_inj.mp UInt8.toNat_inj.mp))
        have field : ¬ num (be 66 (num (b :: xs).toArray % 2^527)) < p := by
          rw [Triple.num_be _ _ (by omega), num_cons, size]
          unfold p B
          omega
        unfold liftX guard
        dsimp only
        rw [ite_eq_right (fun h => field h.2)]
        rfl
    · have h : xs.length + 1 ≠ 66 := by omega
      simp [decode, unpack, size, h]

-- Digits are in processing order (least significant first). Each triple
-- contains an input byte, a modulus byte and an output byte.
structure Digit where
  x : Int
  modulus : Int
  out : Int

def value (field : Digit → Int) : List Digit → Int
  | [] => 0
  | d :: tail => field d + 256 * value field tail

-- Applying the signed carry and subtracting a multiple of a modulus byte
-- leaves an output byte and the carry into the next column. Kani checks
-- this identity for the actual Rust operation and bounds both carries.
def steps (q : Int) : List Digit → Int → Int → Prop
  | [], carry, final => final = carry
  | d :: tail, carry, final =>
      ∃ next, d.out + 256 * next = d.x - q*d.modulus + carry ∧
        steps q tail next final

theorem subtraction (q : Int) (ds : List Digit) (carry final : Int)
    (h : steps q ds carry final) :
    value Digit.out ds + 256^ds.length * final =
      value Digit.x ds - q * value Digit.modulus ds + carry := by
  induction ds generalizing carry with
  | nil => simp only [steps] at h; simp [value,h]
  | cons d tail ih =>
    obtain ⟨next, first, rest⟩ := h
    have eq := ih next rest
    simp only [value, List.length_cons, Int.pow_succ, Int.mul_add, Int.mul_assoc]
    rw [Int.mul_left_comm q 256, Int.mul_left_comm _ 256 final]
    omega

theorem subtract_exact (q : Int) (ds : List Digit) (h : steps q ds 0 0) :
    value Digit.out ds = value Digit.x ds - q * value Digit.modulus ds := by
  simpa using subtraction q ds 0 0 h

-- The first seven bits select q. After subtracting q*n the result fits in
-- [0,2*n), so one comparison and optional subtraction finish the reduction.
def reduce (x : Nat) := Wire.once (x - (x / 2^521) * n)

theorem bounds (x : Nat) (size : x < 2^528) :
    x / 2^521 ≤ 127 ∧ (x / 2^521) * n ≤ x ∧ x - (x / 2^521) * n < 2*n := by
  unfold n
  omega

theorem reduce_exact (x : Nat) (size : x < 2^528) : reduce x = x % n := by
  obtain ⟨_, le, lt⟩ := bounds x size
  let y := x - (x / 2^521) * n
  have h : y % n = x % n := by
    conv => rhs; rw [← Nat.sub_add_cancel le]
    exact (Nat.add_mul_mod_self_right y (x / 2^521) n).symm
  change Wire.once y = _
  rw [← h]
  unfold Wire.once
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ y)]
    exact (Nat.mod_eq_of_lt (by unfold y; omega)).symm

-- Connect a completed bytewise pass to the natural-number model. The
-- second pass is the same subtraction with multiplier one if needed.
theorem loop_reduce (x : Nat) (size : x < 2^528) (first : List Digit)
    (input : value Digit.x first = x) (order : value Digit.modulus first = n)
    (ran : steps (x / 2^521 : Nat) first 0 0) :
    Wire.once (value Digit.out first).toNat = x % n := by
  rw [subtract_exact _ _ ran, input, order, ← Int.natCast_mul, ← Int.ofNat_sub (bounds x size).2.1,
    Int.toNat_natCast]
  exact reduce_exact x size

theorem high_bits (b : UInt8) (xs : List UInt8) (size : xs.length = 65) :
    num (b :: xs).toArray / 2^521 = b.toNat / 2 := by
  have h := num_tail_bound xs
  rw [size] at h
  rw [num_cons, size]
  omega

def challenge (r pk m : Bytes) :=
  reduce (num (Wire.transcript shake 66 "schnorr/challenge" [r, pk, m]))

theorem challenge_exact (r pk m : Bytes) :
    challenge r pk m = hash shake "schnorr/challenge" [r, pk, m] := by
  rw [challenge, Wire.transcript_exact, P521.Spec.hash, reduce_exact]
  generalize h : derive shake 66 "schnorr/challenge" [r,pk,m] = bs
  have len : bs.size = 66 := by rw [← h]; exact Wire.shake_width _ _
  have bound := num_tail_bound bs.toList
  simpa [len, show 256^66 = 2^528 by decide] using bound

-- The response is sent unchanged to the backend. Its contract includes
-- rejecting responses outside the scalar range, even if the equation holds.
abbrev Check := J → J → Nat → Nat → Bool

def verifyWith (check : Check) (pk m sig : Bytes) : Bool :=
  if sig.size = 132 then
    let r := sig.extract 0 66
    match decode pk, decode r with
    | some key, some nonce =>
      check key nonce (num (sig.extract 66 132)) (challenge r pk m)
    | _, _ => false
  else false

def Contract (check : Check) : Prop :=
  ∀ pk r key nonce s e, unpack pk = some key → unpack r = some nonce →
    e < n → check key nonce s e =
    if s < n then
      let q := plus [base s, times (n-e) key]
      q.z != 0 && q.y % 2 == nonce.y % 2 && q.x == nonce.x
    else false

theorem verify_exact (check : Check) (ok : Contract check) (pk m sig : Bytes) :
    verifyWith check pk m sig = verify shake pk m sig := by
  have small : hash shake "schnorr/challenge" [sig.extract 0 66, pk, m] < n :=
    Nat.mod_lt _ (by decide : 0 < n)
  by_cases len : sig.size = 132
  · simp only [verifyWith, verify, equation, decode_exact, challenge_exact, len, ite_true]
    cases ka : unpack pk with
    | none => rfl
    | some key =>
      cases ra : unpack (sig.extract 0 66) with
      | none => rfl
      | some nonce =>
        simp only [ok _ _ _ _ _ _ ka ra small]
        by_cases within : num (sig.extract 66 132) < n <;> simp [within, guard] <;> rfl
  · simp [verifyWith, verify, equation, len, guard]
    rfl

end Fastp
