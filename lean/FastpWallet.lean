import Fastp
import Envelope

open P521 P521.Spec
namespace Fastp.Wallet
set_option exponentiation.threshold 2048

-- Validated keys carry the original bytes and the point they decode to.
-- The challenge must continue to use the original packed bytes.
structure Input where
  key : Bytes
  message : Bytes
  sig : Bytes

def one (check : Check) (i : Input) := verifyWith check i.key i.message i.sig
def reference (i : Input) := verify shake i.key i.message i.sig

def matchesPoints (i : Input) (p : J × J) : Prop :=
  i.sig.size = 132 ∧ decode i.key = some p.1 ∧ decode (i.sig.extract 0 66) = some p.2

def checked (check : Check) (i : Input) (p : J × J) : Bool :=
  check p.1 p.2 (num (i.sig.extract 66 132))
    (challenge (i.sig.extract 0 66) i.key i.message)

theorem reused_key (check : Check) (ok : Contract check)
    (i : Input) (p : J × J) (valid : matchesPoints i p) :
    checked check i p = reference i := by
  rw [reference, ← verify_exact check ok]
  simp [checked, verifyWith, valid.1, valid.2.1, valid.2.2]

-- A failed group decode falls back to individual checks. A successful call
-- must deliver one matching pair in order for every item. No assumption is
-- made about which groups the decoder can handle or which signatures pass.
inductive Aligned : List Input → List (J × J) → Prop where
  | nil : Aligned [] []
  | cons {i p xs ps} : matchesPoints i p → Aligned xs ps → Aligned (i :: xs) (p :: ps)

abbrev Lift := List Input → Option (List (J × J))

def group (check : Check) (lift : Lift) (xs : List Input) : List Bool :=
  match lift xs with
  | none => xs.map (one check)
  | some ps => List.zipWith (checked check) xs ps

theorem group_exact (check : Check) (ok : Contract check) (lift : Lift)
    (sound : ∀ xs ps, lift xs = some ps → Aligned xs ps)
    (xs : List Input) : group check lift xs = xs.map reference := by
  unfold group
  cases h : lift xs with
  | none => exact List.map_congr_left (fun i _ => verify_exact check ok i.key i.message i.sig)
  | some ps =>
    dsimp only
    have valid := sound xs ps h
    clear h
    induction valid with
    | nil => rfl
    | cons rel _ ih =>
      simp only [List.zipWith_cons_cons, List.map_cons]
      rw [reused_key check ok _ _ rel, ih]

theorem groups_exact (check : Check) (ok : Contract check) (lift : Lift)
    (sound : ∀ xs ps, lift xs = some ps → Aligned xs ps)
    (groups : List (List Input)) :
    groups.flatMap (group check lift) = groups.flatten.map reference := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.flatten_cons, List.map_append, group_exact check ok lift sound, ih]

def readPublic (raw : Bytes) : Option Wire.Envelope.Fields := do
  guard (Wire.Envelope.header raw ∧ raw[6]! = 1 ∧ Wire.Envelope.origin raw)
  let key := raw.extract 80 146
  let _ ← decode key
  return (1,raw[7]!.toNat,raw.extract 8 12,num (raw.extract 12 16),raw.extract 16 80,key)

theorem read_exact (raw : Bytes) :
    readPublic raw = (readNode raw).filter (fun f => f.1 == 1) := by
  rw [show (1 : UInt8) = Wire.Envelope.kind true by rfl, ← Wire.Envelope.typed_read]
  simp [readPublic, Wire.Envelope.parse, Wire.Envelope.kind, decode_exact]

theorem fingerprint_exact (key : Bytes) :
    (Wire.transcript shake 32 "hd/id" [key]).extract 0 4 = fingerprint shake key := by
  rw [Wire.transcript_exact]
  rfl

def normal (chain key : Bytes) (i : Nat) :=
  let block := Wire.transcript shake 130 "hd/normal" [chain, key, be 4 i]
  (reduce (num (block.extract 0 66)), block.extract 66 130)

theorem normal_exact (chain key : Bytes) (i : Nat) :
    normal chain key i = P521.Spec.split shake "hd/normal" [chain, key, be 4 i] := by
  simp only [normal, Wire.transcript_exact, P521.Spec.split]
  rw [reduce_exact]
  generalize h : derive shake 130 "hd/normal" _ = bs
  have len : bs.size = 130 := by rw [← h]; exact Wire.shake_width _ _
  have bound := num_tail_bound (bs.extract 0 66).toList
  have size : (bs.extract 0 66).toList.length = 66 := by simp [len]
  rw [size, Array.toArray_toList] at bound
  exact bound

-- The grouped verdict rejects empty input and mismatched output lengths.
def accept (count : Nat) (verdicts : List Bool) :=
  count != 0 && verdicts.length == count && verdicts.all id

theorem accept_exact (check : Check) (ok : Contract check) (lift : Lift)
    (sound : ∀ xs ps, lift xs = some ps → Aligned xs ps)
    (groups : List (List Input)) (count : Nat) :
    accept count (groups.flatMap (group check lift)) =
      (count != 0 && groups.flatten.length == count && groups.flatten.all reference) := by
  rw [groups_exact check ok lift sound]
  simp only [accept, List.length_map, List.all_map, Function.id_comp]

-- Equality of the compressed SEC1 points exactly tests the x coordinate
-- and parity when both x values fit their fixed-width encodings.
theorem sec_eq (a b : J) (ha : a.x < 256^66) (hb : b.x < 256^66) :
    sec a = sec b ↔ a.y % 2 = b.y % 2 ∧ a.x = b.x := by
  constructor
  · intro eq
    unfold sec at eq
    obtain ⟨tags, points⟩ := Array.append_inj eq (by rfl)
    have hx := congrArg num points
    rw [Triple.num_be _ _ ha, Triple.num_be _ _ hb] at hx
    refine ⟨?_, hx⟩
    rcases (show a.y % 2 = 0 ∨ a.y % 2 = 1 by omega) with h | h <;>
      rcases (show b.y % 2 = 0 ∨ b.y % 2 = 1 by omega) with k | k <;>
      rw [h, k] at tags ⊢ <;> first | rfl | contradiction
  · rintro ⟨hy, hx⟩
    rw [sec, sec, hx, hy]

-- With h = n - 1 the backend's equation computes tG + parent.
-- The group assumptions are restricted to this one successfully decoded
-- parent and the supplied scalar, not arbitrary triples of coordinates.
theorem child_equation (check : Check) (ok : Contract check)
    (pk child : Bytes) (p q : J) (t : Nat)
    (parentOk : unpack pk = some p) (childOk : unpack child = some q) (small : t < n)
    (onePoint : times 1 p = p)
    (comm : plus [base t,p] = plus [p,base t])
    (hx : (plus [p,base t]).x < 256^66) (hq : q.x < 256^66) :
    check p q t (n-1) = true ↔
      (plus [p,base t]).z ≠ 0 ∧ sec (plus [p,base t]) = sec q := by
  rw [ok pk child p q t (n-1) parentOk childOk (by decide),
    ite_eq_left small, show n - (n - 1) = 1 by decide, onePoint, comm, sec_eq _ _ hx hq]
  simp [and_assoc]


-- With a requested non-hardened index and consistent point encodings,
-- checking the chain and the equation is equivalent to public derivation.
-- Header policy (depth, index, fingerprint) is checked separately.
theorem public_child_exact (check : Check) (ok : Contract check)
    (p q : J) (parentSEC childKey chain childChain : Bytes) (i t : Nat) (nextChain : Bytes)
    (index : i < 2^31) (secOk : unpackSEC parentSEC = some p)
    (parentOk : unpack (pack p) = some p) (childOk : unpack childKey = some q)
    (derived : normal chain (pack p) i = (t, nextChain))
    (onePoint : times 1 p = p)
    (comm : plus [base t,p] = plus [p,base t])
    (hx : (plus [p,base t]).x < 256^66) (hq : q.x < 256^66) :
    (childChain = nextChain ∧ check p q t (n-1) = true) ↔
      publicChild shake (parentSEC,chain) i = some (sec q, childChain) := by
  rw [normal_exact] at derived
  have small : t < n := by
    have eq := congrArg Prod.fst derived
    simp only [P521.Spec.split] at eq
    rw [← eq]
    exact Nat.mod_lt _ (by decide)
  rw [child_equation check ok _ _ _ _ _ parentOk childOk small onePoint comm hx hq]
  by_cases finite : (plus [p,base t]).z = 0
  · simp [publicChild, index, secOk, derived, finite, guard]
    exact nofun
  · simp [publicChild, index, secOk, derived, finite, guard]
    rw [and_comm, eq_comm (a := childChain)]

-- The public-only bridge must return the affine sum and fail on infinity.
-- Treat the implementation of the group operation as a backend contract.
abbrev AddPublic := J → Nat → Option J

def AddContract (add : AddPublic) : Prop :=
  ∀ p t, t < n → add p t =
    if (plus [p,base t]).z = 0 then none else some (plus [p,base t])

def childPoint (add : AddPublic) (p : J) (chain : Bytes) (depth i : Nat) :
    Option (J × Bytes) := do
  guard (depth < 255 ∧ i < 2^31)
  let (t,cc) := normal chain (pack p) i
  let q ← add p t
  return (q,cc)

theorem derive_exact (add : AddPublic) (ok : AddContract add) (p : J) (raw chain : Bytes)
    (depth i : Nat) (decoded : unpackSEC raw = some p) :
    (childPoint add p chain depth i).map (fun (q,cc) => (sec q,cc)) =
    if depth < 255 then publicChild shake (raw,chain) i else none := by
  by_cases hd : depth < 255
  · by_cases hi : i < 2^31
    · generalize h : P521.Spec.split shake "hd/normal" [chain, pack p, be 4 i] = v
      obtain ⟨t,cc⟩ := v
      have small : t < n := by
        have eq := congrArg Prod.fst h
        simp only [P521.Spec.split] at eq
        rw [← eq]
        exact Nat.mod_lt _ (by decide)
      by_cases inf : (plus [p,base t]).z = 0 <;>
        simp [childPoint, publicChild, hd, hi, decoded, normal_exact, h, ok p t small, inf, guard] <;> rfl
    · simp [childPoint, publicChild, hd, hi, guard]
      rfl
  · simp [childPoint, hd, guard]

-- The packed public envelope matches the draft's hdRecord encoding.
theorem derived_envelope (p q : J) (cc : Bytes) (depth i : Nat) :
    text "P521" ++ #[4,1,1,(depth+1).toUInt8] ++
      (Wire.transcript shake 32 "hd/id" [pack p]).extract 0 4 ++ be 4 i ++ cc ++ pack q =
    text "P521" ++ #[4,1,1,(depth+1).toUInt8] ++
      fingerprint shake (pack p) ++ be 4 i ++ cc ++ pack q := by
  rw [fingerprint_exact]

end Fastp.Wallet
