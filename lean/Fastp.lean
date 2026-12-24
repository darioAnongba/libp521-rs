import FastpBackend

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
