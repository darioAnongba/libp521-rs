import Packed
import PackedBytes
import Invariants

/- Bridge between a model of the Rust byte operations and the pinned libp521
   specification. The imported modules are built by check-reference.sh. -/
open P521 P521.Spec
namespace Wire
set_option exponentiation.threshold 1024

theorem same_order : Packed521.order = n := rfl

-- PublicKey::from_bytes checks reserved bits before constructing the two
-- leading SEC bytes. PublicKey::to_bytes takes the low bit of canonical Y.
theorem accepted_headers (b : UInt8) :
    b &&& 0x7e = 0 ↔ b = 0 ∨ b = 1 ∨ b = 128 ∨ b = 129 := by
  bv_decide

theorem reconstruct (b : UInt8) (valid : b &&& 0x7e = 0) :
    let tag := (2 : UInt8) ||| (b >>> 7)
    let high := b &&& 1
    high ||| ((tag &&& 1) <<< 7) = b := by
  dsimp
  bv_decide

-- Local transport only. Restore the original header before hashing.
theorem compact_roundtrip (r s : UInt8) (hr : r &&& 0x7e = 0) (hs : s ≤ 1) :
    let b := r ||| (s <<< 1)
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

-- SHAKE is a parameter here. Only the exact output width is required.
theorem draw (s : Profile) (tag : String) (parts : List Bytes)
    (size : (Packed.derive s 66 tag parts).size = 66) :
    splitReduce (Packed.derive s 66 tag parts) = Packed.hash s tag parts :=
  split_correct _ size

theorem hd (s : Profile) (tag : String) (parts : List Bytes)
    (size : (Packed.derive s 130 tag parts).size = 130) :
    let block := Packed.derive s 130 tag parts
    (splitReduce (block.extract 0 66), block.extract 66 130) = Packed.split s tag parts ∧
    (block.extract 66 130).size = 64 := by
  intro block
  have h : block.size = 130 := size
  rw [split_correct _ (by simp [h])]
  exact ⟨rfl, by simp [h]⟩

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

def hex (bs : Bytes) : String := Id.run do
  let digits := "0123456789abcdef".toList.toArray
  let mut text := ""
  for b in bs do
    text := text.push digits[b.toNat / 16]! |>.push digits[b.toNat % 16]!
  return text

end Wire

-- Columns: raw input, full reduction, canonical scalar, batch coefficient.
def main : IO Unit := do
  for x in [0,1,2^520-1,2^520,n-1,n,n+1,2^521-1,2^521,2^521+1,
      2^527+1,127*n,128*n-1,128*n,2^528-1] do
    let bs := be 66 x
    let a := Wire.mask bs
    let strict := if x < n then "yes" else "no"
    let weight := if 0 < a ∧ a < n then Wire.hex (be 66 a) else "-"
    IO.println s!"{Wire.hex bs} {Wire.hex (be 66 (Wire.splitReduce bs))} {strict} {weight}"
