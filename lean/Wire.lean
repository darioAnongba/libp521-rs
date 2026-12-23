import Packed
import Drafts
import PackedBytes
import Invariants
import Rules

/- Bridge between a model of the Rust byte operations and the pinned libp521
   specification. The imported modules are built by check-reference.sh. -/
open P521 P521.Spec
namespace Wire
set_option exponentiation.threshold 1024

theorem same_order : Packed521.order = n := rfl

-- PublicKey::from_bytes checks reserved bits before constructing the two
-- leading SEC bytes. PublicKey::to_bytes takes the low bit of canonical Y.
-- Evaluate all 256 headers in the kernel. This keeps the decoding proof
-- independent of the native decision procedure.
set_option maxRecDepth 4096 in
theorem accepted_headers (b : UInt8) :
    b &&& 0x7e = 0 ↔ b = 0 ∨ b = 1 ∨ b = 128 ∨ b = 129 := by
  have cases : ∀ i : Fin 256, let x := i.val.toUInt8
      x &&& 0x7e = 0 ↔ x = 0 ∨ x = 1 ∨ x = 128 ∨ x = 129 := by decide +kernel
  simpa using cases ⟨b.toNat, b.toNat_lt⟩

theorem reconstruct (b : UInt8) (valid : b &&& 0x7e = 0) :
    let tag := (2 : UInt8) ||| (b >>> 7)
    let high := b &&& 1
    high ||| ((tag &&& 1) <<< 7) = b := by
  dsimp
  bv_decide

-- Optional for draft 4, mandatory for drafts 5 and 6. Restore the original header before hashing.
theorem compact_roundtrip (r s : UInt8) (hr : r &&& 0x7e = 0) (hs : s ≤ 1) :
    let b := r ||| ((s &&& 1) <<< 1)
    b &&& 0x7c = 0 ∧ b &&& 0x81 = r ∧ (b >>> 1) &&& 1 = s := by
  dsimp
  bv_decide

theorem encode (q : J) (hx : q.x < p) :
    packSEC (#[2+(q.y%2).toUInt8] ++ be 66 q.x) = Packed.pack q :=
  packSEC_eq q hx

-- Model the one-subtraction primitive. The low input replaces the first
-- byte with zero. The scalar multiplication and addition use field residues.
def once (x : Nat) := if x < n then x else x - n

def splitReduce (bs : Bytes) : Nat :=
  match bs.toList with
  | [] => 0
  | b :: tail =>
    ((b.toNat * once (2^520)) % n + once (num (0 :: tail).toArray)) % n

theorem split_correct (bs : Bytes) (size : bs.size = 66) :
    splitReduce bs = num bs % n := by
  unfold splitReduce
  have len : bs.toList.length = 66 := by simpa using size
  rw [← (show bs.toList.toArray = bs from Array.toArray_toList)]
  generalize bs.toList = xs at len ⊢
  cases xs with
  | nil => contradiction
  | cons b tail =>
    have ht : tail.length = 65 := by simpa using len
    have small := num_tail_bound tail
    rw [ht] at small
    have radix : 256^65 = 2^520 := by decide
    have below : 2^520 < n := by decide
    rw [radix] at small
    simp only [num_cons,ht,radix,show (0:UInt8).toNat = 0 by rfl,Nat.zero_mul,Nat.zero_add,once,ite_eq_left below,
      ite_eq_left (Nat.lt_trans small below),Nat.mod_add_mod]

def mask (bs : Bytes) : Nat :=
  match bs.toList with
  | [] => 0
  | b :: tail => num ((b &&& 1) :: tail).toArray

theorem mask_correct (bs : Bytes) (size : bs.size = 66) :
    mask bs = num bs % 2^521 := by
  unfold mask
  have len : bs.toList.length = 66 := by simpa using size
  rw [← (show bs.toList.toArray = bs from Array.toArray_toList)]
  generalize bs.toList = xs at len ⊢
  cases xs with
  | nil => contradiction
  | cons b tail =>
    have ht : tail.length = 65 := by simpa using len
    have small := num_tail_bound tail
    rw [ht] at small
    have bit : (b &&& 1).toNat = b.toNat % 2 := by
      rw [UInt8.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod b.toNat 1
    simp only [num_cons,ht,bit]
    omega

-- The masked input is below 2n, even at 2^521 - 1. This is the
-- precondition for the one-subtraction Reduce primitive used in v6.
theorem masked_correct (bs : Bytes) (size : bs.size = 66) :
    once (mask bs) = num bs % 2^521 % n := by
  rw [mask_correct bs size]
  have small := Nat.mod_lt (num bs) (by decide : 0 < 2^521)
  have bound : 2^521 < 2*n := by decide
  unfold once
  split
  · exact (Nat.mod_eq_of_lt (by assumption)).symm
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ num bs % 2^521)]
    exact (Nat.mod_eq_of_lt (by omega)).symm

def convertDraw (bs : Bytes) :=
  if masked then once (mask bs) else splitReduce bs

theorem convert_correct (bs : Bytes) (size : bs.size = 66) :
    convertDraw bs = (if masked then num bs % 2^521 else num bs) % n := by
  unfold convertDraw
  split
  · exact masked_correct bs size
  · exact split_correct bs size

-- SHAKE is a parameter here. Only the exact output width is required.
theorem draw (s : Profile) (tag : String) (parts : List Bytes)
    (size : (Packed.derive s 66 tag parts).size = 66) :
    convertDraw (Packed.derive s 66 tag parts) = Packed.hash s tag parts :=
  convert_correct _ size

theorem hd (s : Profile) (tag : String) (parts : List Bytes)
    (size : (Packed.derive s 130 tag parts).size = 130) :
    let block := Packed.derive s 130 tag parts
    (convertDraw (block.extract 0 66), block.extract 66 130) = Packed.split s tag parts ∧
    (block.extract 66 130).size = 64 := by
  intro block
  have h : block.size = 130 := size
  rw [convert_correct _ (by simp [h])]
  exact ⟨rfl, by simp [h]⟩

-- A drawn scalar and a received scalar have different acceptance rules.
-- Connect our byte model directly to the checked (fallible) upstream model.
def batchWeight (bs : Bytes) : Option Nat := do
  guard (bs.size = 66)
  let a := mask bs
  guard (0 < a ∧ a < n)
  return a

theorem coefficient_exact (bs : Bytes) : batchWeight bs = coefficient bs := by
  by_cases h : bs.size = 66
  · simp only [batchWeight, coefficient, mask_correct bs h]
  · simp [batchWeight, coefficient, h, guard]
    rfl

-- Incremental framing, in the order used by transcript::expand. Model
-- lengths as natural numbers representable by the eight-byte framing.
def absorb (h data : Bytes) := (h ++ be 8 data.size) ++ data

def transcript (s : Profile) (len : Nat) (label : String) (parts : List Bytes) :=
  let init := [text domain, text s.id, text label].foldl absorb #[]
  s.expand (parts.foldl absorb (init ++ be 8 len)) len

theorem transcript_exact (s : Profile) (len : Nat) (label : String) (parts : List Bytes) :
    transcript s len label parts = derive s len label parts := by
  have step : absorb = fun h data => h ++ frame data := by
    funext h data
    simp [absorb, frame, Array.append_assoc]
  simp [transcript, step, derive, domain]

def scalarDraw (s : Profile) (label : String) (parts : List Bytes) :=
  convertDraw (transcript s 66 label parts)

-- The only XOF hypothesis here concerns output length, not randomness.
def Width (s : Profile) := ∀ input len, (s.expand input len).size = len

-- A loop with one output byte per iteration can be measured without
-- reasoning about the contents of the permutation lanes.
private theorem countEach {α β : Type} (measure : β → Nat)
    (step : α → β → Id (ForInStep β))
    (grows : ∀ a b, (step a b).run = .yield (step a b).run.value ∧
      measure (step a b).run.value = measure b + 1)
    (xs : List α) (init : β) :
    measure (forIn xs init step).run = xs.length + measure init := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    have h := grows x init
    cases e : step x init with
    | done _ => simp [Id.run,e] at h
    | yield next =>
      have size : measure next = measure init + 1 := by
        simpa only [Id.run,e,ForInStep.value] using h.2
      simp only [List.forIn_cons,e,bind,Id.run]
      simp only [Id.run] at ih
      rw [ih next, size, List.length_cons]
      omega

theorem shake_width : Width shake := by
  intro msg size
  change (shake256 msg size).size = size
  simp only [shake256, Id.run, bind, pure, Std.Legacy.Range.forIn_eq_forIn_range']
  apply Eq.trans (countEach (fun s : Array UInt64 × Bytes => s.2.size) _ _ _ _)
  · simp [Std.Legacy.Range.size]
  · intro i s
    split <;> simp [Id.run,ForInStep.value]

theorem hash_exact (s : Profile) (width : Width s) (label : String) (parts : List Bytes) :
    scalarDraw s label parts = hash s label parts := by
  rw [scalarDraw, transcript_exact]
  exact convert_correct _ (width _ _)

-- Model left zero extension of a big-endian short challenge. Neither
-- truncation after a wider request nor modular wrap is permitted here.
def pad (bs : Bytes) := (List.replicate 34 (0 : UInt8) ++ bs.toList).toArray

theorem pad_exact (bs : Bytes) : num (pad bs) = num bs := by
  have zeroes (k : Nat) :
      num (List.replicate k (0 : UInt8) ++ bs.toList).toArray = num bs := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append, num_cons, ih]
      simp
  exact zeroes 34

theorem short_exact (bs : Bytes) (size : bs.size = 32) :
    (pad bs).size = 66 ∧ num bs < n ∧ once (num (pad bs)) = num bs % 2^256 := by
  have bound := num_tail_bound bs.toList
  rw [Array.toArray_toList, Array.length_toList, size, show 256^32 = 2^256 by decide] at bound
  have small := Nat.lt_trans bound (show 2^256 < n by decide)
  refine ⟨by simp [pad, size], small, ?_⟩
  rw [pad_exact, once, ite_eq_left small, Nat.mod_eq_of_lt bound]

def challenge (s : Profile) (parts : List Bytes) :=
  if short then once (num (pad (transcript s 32 "schnorr/challenge" parts)))
  else scalarDraw s "schnorr/challenge" parts

theorem challenge_exact (s : Profile) (width : Width s) (parts : List Bytes) :
    challenge s parts = if short then num (derive s 32 "schnorr/challenge" parts) % 2^256
                        else hash s "schnorr/challenge" parts := by
  unfold challenge
  split
  · rw [transcript_exact]
    exact (short_exact _ (width _ _)).2.2
  · exact hash_exact s width _ _

-- Signing and adaptor signing XOR the entire 66-byte private encoding.
-- A zip would silently truncate on a short mask, so prove its width before
-- using the per-byte specification in the Rust harness.
def nonceInput (s : Profile) (d : Nat) (aux : Bytes) : Bytes :=
  (be 66 d).zipWith (· ^^^ ·) (transcript s 66 "schnorr/aux" [aux])

theorem nonce_input_exact (s : Profile) (width : Width s) (d : Nat) (aux : Bytes) :
    (nonceInput s d aux).size = 66 ∧
    ∀ i : Nat, i < 66 → (nonceInput s d aux)[i]! =
      ((be 66 d)[i]! ^^^ (derive s 66 "schnorr/aux" [aux])[i]!) := by
  have h : (derive s 66 "schnorr/aux" [aux]).size = 66 := width _ _
  have k : (be 66 d).size = 66 := by simp [be]
  simp only [nonceInput, transcript_exact]
  have len : ((be 66 d).zipWith (· ^^^ ·) (derive s 66 "schnorr/aux" [aux])).size = 66 := by
    simp [h, k]
  refine ⟨len, ?_⟩
  intro i hi
  rw [getElem!_pos _ _ (by rw [len]; exact hi), getElem!_pos _ _ (by rw [k]; exact hi),
    getElem!_pos _ _ (by rw [h]; exact hi)]
  simp

def signBytes (s : Profile) (d : Nat) (msg aux : Bytes) :=
  let pk := pack (base d)
  let w := nonceInput s d aux
  let k := scalarDraw s "schnorr/nonce" [w,pk,msg]
  let r := pack (base k)
  let e := challenge s [r,pk,msg]
  r ++ be 66 ((k+e*d)%n)

theorem sign_bytes_exact (s : Profile) (width : Width s) (d : Nat) (msg aux : Bytes) :
    signBytes s d msg aux = schnorr s d msg aux := by
  simp only [signBytes, nonceInput, transcript_exact, hash_exact s width, challenge_exact s width, schnorr, response]
  rfl

-- Model failure before release as well as the successful response.
def checked (s : Profile) (sk msg aux : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  let d := num sk
  let w := nonceInput s d aux
  guard (scalarDraw s "schnorr/nonce" [w,pk,msg] ≠ 0)
  let sig := signBytes s d msg aux
  guard (verify s pk msg sig)
  return sig

theorem checked_exact (s : Profile) (width : Width s) (sk msg aux : Bytes) :
    checked s sk msg aux = signChecked s sk msg aux := by
  simp only [checked, nonceInput, transcript_exact, hash_exact s width, sign_bytes_exact s width, signChecked]

def expandNode (s : Profile) (tag : String) (parts : List Bytes) :=
  let block := transcript s 130 tag parts
  (convertDraw (block.extract 0 66), block.extract 66 130)

theorem expand_exact (s : Profile) (width : Width s) (tag : String) (parts : List Bytes) :
    expandNode s tag parts = split s tag parts := by
  rw [expandNode, transcript_exact]
  exact (hd s tag parts (width _ _)).1

def childStep (s : Profile) (parent : Nat × Bytes) (i : Nat) : Option (Nat × Bytes) := do
  guard (i < 2^32)
  let hard := i ≥ 2^31
  let data := if hard then be 66 parent.1 else pack (base parent.1)
  let label := if hard then "hd/hardened" else "hd/normal"
  let (t,c) := expandNode s label [parent.2,data,be 4 i]
  let k := (parent.1 + t)%n
  guard (k ≠ 0)
  return (k,c)

theorem private_path_exact (s : Profile) (width : Width s) (root : Nat × Bytes)
    (indices : List Nat) :
    walk (childStep s) root indices = walk (privateChild s) root indices := by
  have step : childStep s = privateChild s := by
    funext parent i
    simp only [childStep, expand_exact s width, privateChild, child]
    rfl
  rw [step]

-- Instantiate the generic results for the pinned executable SHAKE model.
theorem checked_shake (sk msg aux : Bytes) :
    checked shake sk msg aux = signChecked shake sk msg aux :=
  checked_exact shake shake_width sk msg aux

theorem path_shake (root : Nat × Bytes) (indices : List Nat) :
    walk (childStep shake) root indices = walk (privateChild shake) root indices :=
  private_path_exact shake shake_width root indices

def hex (bs : Bytes) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut text := ""
  for b in bs do
    text := text.push digits[b.toNat / 16]! |>.push digits[b.toNat % 16]!
  return text

end Wire

-- Columns: raw input, full reduction, masked reduction, canonical scalar, batch coefficient.
def main : IO Unit := do
  for x in [0,1,2^520-1,2^520,n-1,n,n+1,2^521-1,2^521,2^521+1,
      2^527+1,127*n,128*n-1,128*n,2^528-1] do
    let bs := be 66 x
    let a := Wire.mask bs
    let strict := if x < n then "yes" else "no"
    let weight := if 0 < a ∧ a < n then Wire.hex (be 66 a) else "-"
    IO.println s!"{Wire.hex bs} {Wire.hex (be 66 (Wire.splitReduce bs))} {Wire.hex (be 66 (Wire.once a))} {strict} {weight}"
