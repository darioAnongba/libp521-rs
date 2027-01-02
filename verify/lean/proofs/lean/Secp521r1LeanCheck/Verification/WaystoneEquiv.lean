import Aeneas
import CoreModels
import Hax
import Secp521r1LeanCheck.Extraction.Types
import Secp521r1LeanCheck.Extraction.Funs
import Secp521r1LeanCheck.Spec.WaystoneWire
import Secp521r1LeanCheck.Spec.WaystoneHash
import Secp521r1LeanCheck.Spec.WaystoneGroup
import Secp521r1LeanCheck.Spec.WaystoneDecision

set_option exponentiation.threshold 600
set_option linter.deprecated.syntax false

namespace Secp521r1LeanCheck.Verification

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open Std.Do WP RustM
open secp521r1_lean_check

/-!
# Equivalence between `secp521r1` (Rust, extracted via `hax` / `charon` + `aeneas`)
# and `WaystoneWire` / `WaystoneHash` / `WaystoneDecision` (Lean 4)
-/

/-- Convert a Rust `Array Std.U8 N` into a `List Nat` of octets. -/
def arrayBytes {N : Std.Usize} (a : Array Std.U8 N) : List Nat :=
  a.val.map (fun b => b.val)

/-- Big-endian natural number value of a byte list (identical to `WaystoneWire.readInt`). -/
def bytesToNat (bs : List Nat) : Nat :=
  WaystoneWire.readInt id Nat.add Nat.mul List.foldl bs

/-- The P-521 field prime `p = 2^521 - 1` from `WaystoneWire.prime`. -/
def waystonePrime : Nat :=
  WaystoneWire.prime id Nat.add Nat.mul

/-- The P-521 group order `n` from `WaystoneWire.order`. -/
def waystoneOrder : Nat :=
  WaystoneWire.order id Nat.add Nat.mul

/-- The 66-byte `bip-schnorr-secp521r1` point encoding from `WaystoneWire.point`. -/
noncomputable def waystonePoint (x y : Nat) : List Nat :=
  WaystoneWire.point id Nat.add Nat.mul Nat.div Nat.mod Nat.pow [] (fun b => [b]) List.append x y

/-- The 66-byte `bip-schnorr-secp521r1` secret scalar encoding from `WaystoneWire.scalar`. -/
noncomputable def waystoneScalar (s : Nat) : List Nat :=
  WaystoneWire.scalar id Nat.add Nat.mul Nat.div Nat.mod Nat.pow [] (fun b => [b]) List.append s

/-- The 131-byte `bip-schnorr-secp521r1` signature encoding from `WaystoneWire.signature`. -/
noncomputable def waystoneSignature (rx ry s : Nat) : List Nat :=
  WaystoneWire.signature id Nat.add Nat.mul Nat.div Nat.mod Nat.pow [] (fun b => [b]) List.append rx ry s

theorem waystonePrime_eq : waystonePrime = 2 ^ 521 - 1 := by
  decide

theorem waystonePrime_eq_pow256 : waystonePrime = 2 * 256 ^ 65 - 1 := by
  rw [waystonePrime_eq]
  have : (2 : Nat) ^ 521 = 2 * 256 ^ 65 := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, ← Nat.pow_succ']
  rw [this]

theorem order_bytes_eq_waystoneOrder :
    bytesToNat (arrayBytes scalar_bytes.ORDER) = waystoneOrder := by
  unfold bytesToNat arrayBytes waystoneOrder scalar_bytes.ORDER
  decide

lemma array_len_eq {T : Type} {N : Std.Usize} (a : Array T N) :
    a.val.length = N.val := a.property

lemma arrayBytes_length {N : Std.Usize} (a : Array Std.U8 N) :
    (arrayBytes a).length = N.val := by
  simp [arrayBytes, a.property]

lemma arrayBytes_getElem {N : Std.Usize} (a : Array Std.U8 N) (i : Nat) (hi : i < N.val) :
    (arrayBytes a)[i]'(by rw [arrayBytes_length]; exact hi) =
      (a.val[i]'(by rw [a.property]; exact hi)).val := by
  simp [arrayBytes]

lemma arrayBytes_mem_lt {N : Std.Usize} (a : Array Std.U8 N) :
    ∀ v ∈ arrayBytes a, v < 256 := by
  intro v hv
  rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
  exact u.hBounds

lemma foldl_base256_init (acc : Nat) (bs : List Nat) :
    bs.foldl (fun a b => a * 256 + b) acc =
      acc * 256 ^ bs.length + bs.foldl (fun a b => a * 256 + b) 0 := by
  induction bs generalizing acc with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (acc * 256 + b), ih b]
    ring

lemma bytesToNat_eq_foldl (bs : List Nat) :
    bytesToNat bs = bs.foldl (fun a b => a * 256 + b) 0 := rfl

lemma bytesToNat_nil : bytesToNat [] = 0 := rfl

lemma bytesToNat_cons (b : Nat) (tl : List Nat) :
    bytesToNat (b :: tl) = b * 256 ^ tl.length + bytesToNat tl := by
  rw [bytesToNat_eq_foldl, List.foldl_cons, Nat.zero_mul, Nat.zero_add,
      foldl_base256_init, ← bytesToNat_eq_foldl]

lemma bytesToNat_append (xs ys : List Nat) :
    bytesToNat (xs ++ ys) = bytesToNat xs * 256 ^ ys.length + bytesToNat ys := by
  rw [bytesToNat_eq_foldl, List.foldl_append, foldl_base256_init,
      ← bytesToNat_eq_foldl, ← bytesToNat_eq_foldl]

lemma bytesToNat_lt_pow (bs : List Nat) (hb : ∀ x ∈ bs, x < 256) :
    bytesToNat bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [bytesToNat_eq_foldl]
  | cons b tl ih =>
    rw [bytesToNat_cons, List.length_cons, Nat.pow_succ']
    have hb0 : b < 256 := hb b (by simp)
    have htl : bytesToNat tl < 256 ^ tl.length := ih (fun x hx => hb x (by simp [hx]))
    have : b * 256 ^ tl.length + bytesToNat tl < (b + 1) * 256 ^ tl.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right _ hb0)

lemma bytesToNat_eq_max_iff (bs : List Nat) (hb : ∀ x ∈ bs, x < 256) :
    bytesToNat bs = 256 ^ bs.length - 1 ↔ ∀ x ∈ bs, x = 255 := by
  induction bs with
  | nil => simp [bytesToNat_eq_foldl]
  | cons b tl ih =>
    rw [bytesToNat_cons, List.length_cons, Nat.pow_succ']
    have hb0 : b < 256 := hb b (by simp)
    have htl_lt : bytesToNat tl < 256 ^ tl.length :=
      bytesToNat_lt_pow tl (fun x hx => hb x (by simp [hx]))
    have hpow : 1 ≤ 256 ^ tl.length := Nat.one_le_pow _ _ (by omega)
    constructor
    · intro heq
      have hb255 : b = 255 := by
        by_contra hne
        have hle : b ≤ 254 := by omega
        have := Nat.mul_le_mul_right (256 ^ tl.length) hle
        omega
      subst hb255
      have htl_max : bytesToNat tl = 256 ^ tl.length - 1 := by omega
      have htl_all := (ih (fun x hx => hb x (by simp [hx]))).1 htl_max
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hmem
      · rfl
      · exact htl_all x hmem
    · intro hall
      have hb255 : b = 255 := hall b (by simp)
      have htl_max : bytesToNat tl = 256 ^ tl.length - 1 :=
        (ih (fun x hx => hb x (by simp [hx]))).2 (fun x hx => hall x (by simp [hx]))
      rw [hb255, htl_max]
      omega

lemma bytesToNat_eq_zero_iff (bs : List Nat) :
    bytesToNat bs = 0 ↔ ∀ x ∈ bs, x = 0 := by
  induction bs with
  | nil => simp [bytesToNat_eq_foldl]
  | cons b tl ih =>
    rw [bytesToNat_cons]
    have hpow : 1 ≤ 256 ^ tl.length := Nat.one_le_pow _ _ (by omega)
    constructor
    · intro h
      have hb0 : b = 0 := by
        by_contra hne
        have : 1 * 256 ^ tl.length ≤ b * 256 ^ tl.length := Nat.mul_le_mul_right _ (by omega)
        omega
      have htl0 : bytesToNat tl = 0 := by rw [hb0] at h; omega
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact hb0
      · exact ih.1 htl0 x hmem
    · intro hall
      have hb0 : b = 0 := hall b (by simp)
      have htl0 : bytesToNat tl = 0 := ih.2 (fun x hx => hall x (by simp [hx]))
      rw [hb0, htl0]; simp

lemma bytesToNat_cons_lt_iff (a b : Nat) (xs ys : List Nat)
    (hlen : xs.length = ys.length)
    (hxs : ∀ v ∈ xs, v < 256) (hys : ∀ v ∈ ys, v < 256) :
    bytesToNat (a :: xs) < bytesToNat (b :: ys) ↔
      a < b ∨ (a = b ∧ bytesToNat xs < bytesToNat ys) := by
  rw [bytesToNat_cons, bytesToNat_cons, hlen]
  have h1 : bytesToNat xs < 256 ^ ys.length := by
    rw [← hlen]; exact bytesToNat_lt_pow xs hxs
  have h2 : bytesToNat ys < 256 ^ ys.length := bytesToNat_lt_pow ys hys
  constructor
  · intro hlt
    by_cases hab : a < b
    · exact Or.inl hab
    · by_cases heq : a = b
      · exact Or.inr ⟨heq, by subst heq; omega⟩
      · exfalso
        have hba : b + 1 ≤ a := by omega
        have := Nat.mul_le_mul_right (256 ^ ys.length) hba
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
  · rintro (hab | ⟨rfl, htail⟩)
    · have : (a + 1) * 256 ^ ys.length ≤ b * 256 ^ ys.length :=
        Nat.mul_le_mul_right _ hab
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · omega

/-- Theorem 1: `scalar_bytes::canonical_field` accepts `x` iff `bytesToNat x < WaystoneWire.prime`. -/
@[spec]
theorem canonical_field_spec (x : Array Std.U8 66#usize) :
    ⦃ ⌜ True ⌝ ⦄
    scalar_bytes.canonical_field x
    ⦃ ⇓ b => ⌜ b = true ↔ bytesToNat (arrayBytes x) < waystonePrime ⌝ ⦄ := by
  have hxlen_val : x.val.length = 66 := by simp [x.property]
  have hxlen : (arrayBytes x).length = 66 := by simpa using arrayBytes_length x
  have hxb : ∀ v ∈ arrayBytes x, v < 256 := arrayBytes_mem_lt x
  have hsplit : arrayBytes x = (x.val[0]'(by omega)).val :: (arrayBytes x).drop 1 := by
    cases h : arrayBytes x with
    | nil => simp [h] at hxlen
    | cons hd tl =>
      have h0 := arrayBytes_getElem x 0 (by simp)
      simp [h] at h0; simp [h0]
  have hdrop_len : ((arrayBytes x).drop 1).length = 65 := by simp [hxlen]
  have hdrop_b : ∀ v ∈ (arrayBytes x).drop 1, v < 256 := fun v hv => hxb v (List.mem_of_mem_drop hv)
  have hdrop_lt : bytesToNat ((arrayBytes x).drop 1) < 256 ^ 65 := by
    have := bytesToNat_lt_pow ((arrayBytes x).drop 1) hdrop_b
    rwa [hdrop_len] at this
  have hval : bytesToNat (arrayBytes x) =
      (x.val[0]'(by omega)).val * 256 ^ 65 + bytesToNat ((arrayBytes x).drop 1) := by
    conv_lhs => rw [hsplit]
    rw [bytesToNat_cons, hdrop_len]
  have hp : waystonePrime = 2 * 256 ^ 65 - 1 := waystonePrime_eq_pow256
  have hmax : bytesToNat ((arrayBytes x).drop 1) = 256 ^ 65 - 1 ↔
      ∀ j, 1 ≤ j → (hj : j < 66) → (x.val[j]'(by omega)).val = 255 := by
    rw [show 256 ^ 65 - 1 = 256 ^ ((arrayBytes x).drop 1).length - 1 by rw [hdrop_len]]
    rw [bytesToNat_eq_max_iff _ hdrop_b]
    constructor
    · intro hall j hj1 hj66
      have hmem : (arrayBytes x)[j]'(by rw [hxlen]; omega) ∈ (arrayBytes x).drop 1 := by
        rw [List.mem_iff_getElem]
        refine ⟨j - 1, by rw [hdrop_len]; omega, ?_⟩
        rw [List.getElem_drop]; congr 1; omega
      have := hall _ hmem
      have hg := arrayBytes_getElem x j (by simp; omega)
      exact hg ▸ this
    · intro hall v hv
      rw [List.mem_iff_getElem] at hv
      rcases hv with ⟨k, hk, rfl⟩
      rw [List.getElem_drop]
      have hk66 : 1 + k < 66 := by rw [hdrop_len] at hk; omega
      have hg := arrayBytes_getElem x (1 + k) (by simp; omega)
      rw [hg]
      exact hall (1 + k) (by omega) hk66
  mvcgen -trivial [scalar_bytes.canonical_field, scalar_bytes.canonical_field_loop,
    scalar_bytes.canonical_field_loop.body]
  case vc3.γ => exact Nat
  case vc6.termination => exact fun i => 66 - i.val
  case vc5.rel => exact (· < ·)
  case vc7.hwf => exact wellFounded_lt
  case vc4.inv =>
    exact fun i => ∃ (_ : 1 ≤ i.val) (_ : i.val ≤ 66),
      ∀ j, 1 ≤ j → (hj : j < i.val) → (x.val[j]'(by omega)).val = 255
  case vc1.hQ =>
    constructor
    · intro h; cases h
    · intro hlt
      rw [hval, hp] at hlt
      have h0 : 2 ≤ (x.val[0]'(by omega)).val := by grind
      have := Nat.mul_le_mul_right (256 ^ 65) h0
      omega
  case vc2.hQ =>
    constructor
    · intro _
      rw [hval, hp]
      have h0 : (x.val[0]'(by omega)).val = 0 := by grind
      rw [h0]; omega
    · intro _; trivial
  case vc9.hQ =>
    simp only [PostCond.okAssertion]
    constructor
    · intro _
      have h0 : (x.val[0]'(by omega)).val = 1 := by grind
      rw [hval, hp, h0, Nat.one_mul]
      by_contra hge
      have heq : bytesToNat ((arrayBytes x).drop 1) = 256 ^ 65 - 1 := by omega
      have hall := hmax.1 heq
      grind
    · intro _; trivial
  case vc8.h_inv_init =>
    exact ⟨by decide, by decide, fun j hj1 hj2 => by
      have h1 : (1#usize).val = 1 := by decide
      omega⟩
  case vc10.hQ =>
    rename_i r0 _ _ _ i hinv _ ri _ _ i2 _
    rcases hinv with ⟨h1, h2, hall⟩
    have hi2_val : i2.val = i.val + 1 := by clear hval hmax hdrop_lt hdrop_b hdrop_len hsplit hxb hxlen hp; scalar_tac
    have hilt : i.val < 66 := by clear hval hmax hdrop_lt hdrop_b hdrop_len hsplit hxb hxlen hp; scalar_tac
    refine ⟨⟨by omega, by omega, ?_⟩, Or.inl (by omega)⟩
    intro j hj1 hj2
    by_cases hji : j < i.val
    · exact hall j hj1 hji
    · have hjeq : j = i.val := by omega
      subst hjeq
      clear hval hmax hdrop_lt hdrop_b hdrop_len hsplit hxb hxlen hp
      grind
  case vc13.hQ =>
    simp only [PostCond.okAssertion]
    constructor
    · intro h; cases h
    · intro hlt
      rename_i r0 _ _ _ i hinv _
      rcases hinv with ⟨h1, h2, hall⟩
      have h0 : (x.val[0]'(by omega)).val = 1 := by clear hval hmax hdrop_lt hdrop_b hdrop_len hsplit hxb hxlen hp; grind
      have hi66 : i.val = 66 := by clear hval hmax hdrop_lt hdrop_b hdrop_len hsplit hxb hxlen hp; scalar_tac
      have heq : bytesToNat ((arrayBytes x).drop 1) = 256 ^ 65 - 1 :=
        hmax.2 (fun j hj1 hj66 => hall j hj1 (by omega))
      rw [hval, hp, h0, Nat.one_mul, heq] at hlt
      omega
  all_goals (clear hval hmax hdrop_lt hdrop_b hdrop_len hsplit hxb hxlen hp; scalar_tac)

lemma u8_or_eq_zero_iff (a b : Std.U8) :
    (a ||| b) = 0#u8 ↔ a = 0#u8 ∧ b = 0#u8 := by
  have h1 : ∀ x y : BitVec 8, (x ||| y) = 0#8 ↔ x = 0#8 ∧ y = 0#8 := by
    intro x y
    constructor
    · intro h
      constructor <;> (ext i hi; have hget := congrArg (fun v => v[i]'hi) h; simp [BitVec.getElem_or] at hget ⊢; first | exact hget.1 | exact hget.2)
    · rintro ⟨rfl, rfl⟩; rfl
  have := h1 a.bv b.bv
  constructor
  · intro h
    have hbv : (a ||| b).bv = (0#u8).bv := congrArg (fun u => u.bv) h
    have hb : (a.bv ||| b.bv) = 0#8 := by simpa using hbv
    rcases this.1 hb with ⟨ha, hb'⟩
    exact ⟨UScalar.eq_of_val_eq (by change a.bv.toNat = (0#u8).bv.toNat; rw [ha]; rfl),
           UScalar.eq_of_val_eq (by change b.bv.toNat = (0#u8).bv.toNat; rw [hb']; rfl)⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- Helper spec for `scalar_bytes::subtract_digit` when `multiple = 1` and `carry ∈ {-1, 0}`. -/
@[spec]
theorem subtract_digit_one_spec (input modulus : Std.U8) (carry : Std.I32)
    (hc : carry = 0#i32 ∨ carry = (-1)#i32) :
    ⦃ ⌜ True ⌝ ⦄
    scalar_bytes.subtract_digit input modulus 1#i32 carry
    ⦃ ⇓ p => ⌜ (p.2 = 0#i32 ∨ p.2 = (-1)#i32) ∧
        (p.2 = (-1)#i32 ↔ input.val < modulus.val ∨ (input.val = modulus.val ∧ carry = (-1)#i32)) ⌝ ⦄ := by
  have hin : input.val < 256 := input.hBounds
  have hmod : modulus.val < 256 := modulus.hBounds
  have hcarry : carry.val = 0 ∨ carry.val = -1 := by
    rcases hc with rfl | rfl <;> simp
  mvcgen [scalar_bytes.subtract_digit]
  · -- main postcondition
    rename_i r0 hr0 r1 hr1 r2 hr2 r3 hr3 r4 hr4 r5 hr5_val _ _
    have hi0 : r0.val = (input.val : Int) := by simp [hr0]
    have hi1 : r1.val = (modulus.val : Int) := by simp [hr1]
    have h1 : (1#i32).val = 1 := by decide
    have hi2 : r2.val = r1.val := by rw [hr2, h1, one_mul]
    have hi3 : r3.val = r0.val - r2.val := by simp [hr3]
    have hi4 : r4.val = r3.val + carry.val := by simp [hr4]
    have hval : r4.val = (input.val : Int) - (modulus.val : Int) + carry.val := by omega
    have hshr : r5.val = r4.val / 256 := by
      have h5 : r5.val = r4.val >>> (8#i32).toNat := hr5_val
      have h8 : (8#i32).toNat = 8 := by decide
      rw [h8, Int.shiftRight_eq_div_pow] at h5
      simpa using h5
    have hlt_iff : r4.val < 0 ↔
        input.val < modulus.val ∨ (input.val = modulus.val ∧ carry = (-1)#i32) := by
      rcases hc with rfl | rfl
      · simp only [hval, show (0#i32).val = 0 by decide, add_zero,
          show (0#i32 = (-1)#i32) ↔ False by decide, and_false, or_false]
        omega
      · simp only [hval, show ((-1)#i32).val = -1 by decide, eq_self, and_true]
        omega
    have hdiv : (r4.val < 0 → r5.val = -1) ∧ (0 ≤ r4.val → r5.val = 0) := by
      omega
    have h5_zero : r5 = 0#i32 ↔ r5.val = 0 :=
      ⟨fun h => by simp [h], fun h => IScalar.eq_of_val_eq (by simpa using h)⟩
    have h5_neg : r5 = (-1)#i32 ↔ r5.val = -1 :=
      ⟨fun h => by simp [h], fun h => IScalar.eq_of_val_eq (by simpa using h)⟩
    constructor
    · by_cases hlt : r4.val < 0
      · exact Or.inr (h5_neg.2 (hdiv.1 hlt))
      · exact Or.inl (h5_zero.2 (hdiv.2 (by omega)))
    · rw [h5_neg, ← hlt_iff]; omega
  all_goals scalar_tac

/-- Theorem 2: `scalar_bytes::canonical_scalar` accepts `x` iff `bytesToNat x < WaystoneWire.order`. -/
@[spec]
theorem canonical_scalar_spec (x : Array Std.U8 66#usize) :
    ⦃ ⌜ True ⌝ ⦄
    scalar_bytes.canonical_scalar x
    ⦃ ⇓ b => ⌜ b = true ↔ bytesToNat (arrayBytes x) < waystoneOrder ⌝ ⦄ := by
  have hxlen : (arrayBytes x).length = 66 := by simpa using arrayBytes_length x
  have hnlen : (arrayBytes scalar_bytes.ORDER).length = 66 := by
    simpa using arrayBytes_length scalar_bytes.ORDER
  have hxb : ∀ v ∈ arrayBytes x, v < 256 := arrayBytes_mem_lt x
  have hnb : ∀ v ∈ arrayBytes scalar_bytes.ORDER, v < 256 := arrayBytes_mem_lt scalar_bytes.ORDER
  mvcgen -trivial [scalar_bytes.canonical_scalar, scalar_bytes.canonical_scalar_loop,
    scalar_bytes.canonical_scalar_loop.body]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => p.2.val ≤ 66 ∧ (p.1 = 0#i32 ∨ p.1 = (-1)#i32) ∧
      (p.1 = (-1)#i32 ↔
        bytesToNat ((arrayBytes x).drop p.2.val) <
          bytesToNat ((arrayBytes scalar_bytes.ORDER).drop p.2.val))
  case vc6.h_inv_init =>
    simp [hxlen, hnlen, bytesToNat_nil]
  case vc7.hc =>
    grind
  case vc8 =>
    rename_i s hinv_s hgt i1 hi1 _ r1 hr1 r2 hr2 res hres
    rcases hinv_s with ⟨hle, hbr, hiff⟩
    have hi1_val : i1.val + 1 = s.2.val := by scalar_tac
    have hi1_lt : i1.val < 66 := by omega
    have hdx : (arrayBytes x).drop i1.val =
        r1.val :: (arrayBytes x).drop s.2.val := by
      have hdrop := List.drop_eq_getElem_cons (l := arrayBytes x) (i := i1.val) (by rw [hxlen]; omega)
      rw [hdrop, hi1_val]
      congr 1
      have hg := arrayBytes_getElem x i1.val (by simp; omega)
      grind
    have hdn : (arrayBytes scalar_bytes.ORDER).drop i1.val =
        r2.val :: (arrayBytes scalar_bytes.ORDER).drop s.2.val := by
      have hdrop := List.drop_eq_getElem_cons (l := arrayBytes scalar_bytes.ORDER) (i := i1.val) (by rw [hnlen]; omega)
      rw [hdrop, hi1_val]
      congr 1
      have hg := arrayBytes_getElem scalar_bytes.ORDER i1.val (by simp; omega)
      grind
    have hstep := bytesToNat_cons_lt_iff r1.val r2.val
      ((arrayBytes x).drop s.2.val) ((arrayBytes scalar_bytes.ORDER).drop s.2.val)
      (by simp [hxlen, hnlen])
      (fun v hv => hxb v (List.mem_of_mem_drop hv))
      (fun v hv => hnb v (List.mem_of_mem_drop hv))
    rw [← hdx, ← hdn] at hstep
    refine ⟨⟨by simp; omega, hres.1, ?_⟩, Or.inl (by simp; omega)⟩
    simpa [hstep, hiff] using hres.2
  case vc12.hQ =>
    rename_i s hinv hngt
    have hs0 : s.2.val = 0 := by scalar_tac
    have hiff := hinv.2.2
    rw [hs0, List.drop_zero, List.drop_zero, order_bytes_eq_waystoneOrder] at hiff
    simp only [PostCond.okAssertion]
    mvcgen
    simpa using hiff
  all_goals scalar_tac

/-- Theorem 3: `scalar_bytes::valid_secret` accepts `x` iff `0 < bytesToNat x < WaystoneWire.order`. -/
@[spec]
theorem valid_secret_spec (x : Array Std.U8 66#usize) :
    ⦃ ⌜ True ⌝ ⦄
    scalar_bytes.valid_secret x
    ⦃ ⇓ b => ⌜ b = true ↔ 0 < bytesToNat (arrayBytes x) ∧ bytesToNat (arrayBytes x) < waystoneOrder ⌝ ⦄ := by
  have hxlen_val : x.val.length = 66 := by simp [x.property]
  have hxlen : (arrayBytes x).length = 66 := by simpa using arrayBytes_length x
  have hzero : bytesToNat (arrayBytes x) = 0 ↔
      ∀ j, (hj : j < 66) → (x.val[j]'(by omega)).val = 0 := by
    rw [bytesToNat_eq_zero_iff]
    constructor
    · intro hall j hj
      have hmem : (arrayBytes x)[j]'(by rw [hxlen]; exact hj) ∈ arrayBytes x := List.getElem_mem _
      have hg := arrayBytes_getElem x j (by simp; omega)
      exact hg ▸ hall _ hmem
    · intro hall v hv
      rw [List.mem_iff_getElem] at hv
      rcases hv with ⟨j, hj, rfl⟩
      rw [hxlen] at hj
      rw [arrayBytes_getElem x j (by simp; omega)]
      exact hall j hj
  mvcgen -trivial [scalar_bytes.valid_secret, scalar_bytes.valid_secret_loop,
    scalar_bytes.valid_secret_loop.body, core.hint.black_box]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => 66 - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => ∃ (hle : p.2.val ≤ 66),
      (p.1 = 0#u8 ↔ ∀ j, (hj : j < p.2.val) → (x.val[j]'(by omega)).val = 0)
  case vc6.h_inv_init => exact ⟨by decide, by simp⟩
  case vc7.hQ =>
    rename_i s hinv hlt r hr i2 hi2
    rcases hinv with ⟨hle, hiff⟩
    refine ⟨⟨by scalar_tac, ?_⟩, Or.inl (by scalar_tac)⟩
    constructor
    · intro hor j hj
      rcases (u8_or_eq_zero_iff s.1 r).1 hor with ⟨hs0, hr0⟩
      by_cases hjs : j < s.2.val
      · exact hiff.1 hs0 j hjs
      · have hjeq : j = s.2.val := by scalar_tac
        subst hjeq
        have : r.val = 0 := by simp [hr0]
        grind
    · intro hall
      have hs0 : s.1 = 0#u8 := hiff.2 (fun j hj => hall j (by scalar_tac))
      have hr0 : r = 0#u8 := by
        have := hall s.2.val (by scalar_tac)
        exact UScalar.eq_of_val_eq (by grind)
      exact (u8_or_eq_zero_iff s.1 r).2 ⟨hs0, hr0⟩
  case vc10.hQ =>
    rename_i s hinv hnlt
    rcases hinv with ⟨hle, hiff⟩
    have hs66 : s.2.val = 66 := by scalar_tac
    have hnz : s.1 ≠ 0#u8 ↔ 0 < bytesToNat (arrayBytes x) := by
      rw [← not_iff_not, not_not, show ¬(0 < bytesToNat (arrayBytes x)) ↔ bytesToNat (arrayBytes x) = 0 by omega]
      rw [hzero]
      simpa [hs66] using hiff
    simp only [PostCond.okAssertion]
    mvcgen [core.hint.black_box]
    rename_i r0 hr0 b hb r1 hr1
    have hr0_eq : r0 = (if s.1 ≠ 0#u8 then 1#u8 else 0#u8) := by
      by_cases hs : s.1 = 0#u8
      · simp [hs]; exact UScalar.eq_of_val_eq (by simp_all)
      · simp [hs]; exact UScalar.eq_of_val_eq (by simp_all)
    have hr1_eq : r1 = (if b = true then 1#u8 else 0#u8) := by
      cases b
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
    rw [hr0_eq, hr1_eq]
    by_cases hs : s.1 = 0#u8 <;> cases b <;> simp_all
  all_goals scalar_tac

/-! ## `WaystoneWire` encoding lemmas and helper slice/range specs -/

noncomputable def waystoneBigEndian (width x : Nat) : List Nat :=
  WaystoneWire.bigEndian id Nat.div Nat.mod [] (fun b => [b]) List.append width x

noncomputable def waystoneLow (x : Nat) : List Nat :=
  WaystoneWire.low id Nat.div Nat.mod Nat.pow [] (fun b => [b]) List.append x

lemma waystoneBigEndian_zero (x : Nat) : waystoneBigEndian 0 x = [] := rfl

lemma waystoneBigEndian_succ (w x : Nat) :
    waystoneBigEndian (w + 1) x = waystoneBigEndian w (x / 256) ++ [x % 256] := rfl

lemma waystoneBigEndian_length (w x : Nat) :
    (waystoneBigEndian w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [waystoneBigEndian_succ, ih]

lemma waystoneBigEndian_mem_lt (w x : Nat) :
    ∀ b ∈ waystoneBigEndian w x, b < 256 := by
  induction w generalizing x with
  | zero => intro b hb; cases hb
  | succ w ih =>
    intro b hb
    rw [waystoneBigEndian_succ, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ih (x / 256) b hb
    · exact Nat.mod_lt x (by omega)

lemma bytesToNat_waystoneBigEndian (w x : Nat) :
    bytesToNat (waystoneBigEndian w x) = x % 256 ^ w := by
  induction w generalizing x with
  | zero => simp [waystoneBigEndian_zero, bytesToNat_nil, Nat.mod_one]
  | succ w ih =>
    rw [waystoneBigEndian_succ, bytesToNat_append, List.length_singleton, Nat.pow_one,
        ih (x / 256), bytesToNat_cons, bytesToNat_nil, List.length_nil, Nat.pow_zero,
        Nat.mul_one, Nat.add_zero]
    have hpow : 256 ^ (w + 1) = 256 ^ w * 256 := Nat.pow_succ 256 w
    rw [hpow]
    have h1 : x = 256 * (x / 256) + x % 256 := (Nat.div_add_mod x 256).symm
    have h2 : x / 256 = 256 ^ w * ((x / 256) / 256 ^ w) + (x / 256) % 256 ^ w :=
      (Nat.div_add_mod (x / 256) (256 ^ w)).symm
    have hlt : (x / 256) % 256 ^ w * 256 + x % 256 < 256 ^ w * 256 := by
      have hm1 : (x / 256) % 256 ^ w < 256 ^ w := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
      have hm2 : x % 256 < 256 := Nat.mod_lt _ (by omega)
      have hle : ((x / 256) % 256 ^ w + 1) * 256 ≤ 256 ^ w * 256 := Nat.mul_le_mul_right 256 hm1
      rw [Nat.add_mul, Nat.one_mul] at hle
      omega
    have hdecomp : x = (256 ^ w * 256) * ((x / 256) / 256 ^ w) + ((x / 256) % 256 ^ w * 256 + x % 256) := by
      calc x = 256 * (x / 256) + x % 256 := h1
        _ = 256 * (256 ^ w * ((x / 256) / 256 ^ w) + (x / 256) % 256 ^ w) + x % 256 := by rw [← h2]
        _ = (256 ^ w * 256) * ((x / 256) / 256 ^ w) + ((x / 256) % 256 ^ w * 256 + x % 256) := by ring
    conv_rhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma waystoneBigEndian_bytesToNat (bs : List Nat) (hb : ∀ b ∈ bs, b < 256) :
    waystoneBigEndian bs.length (bytesToNat bs) = bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    have hb_lt : b < 256 := hb b (by simp)
    have hxs_b : ∀ v ∈ xs, v < 256 := fun v hv => hb v (by simp [hv])
    have hlen : (xs ++ [b]).length = xs.length + 1 := by simp
    have hval : bytesToNat (xs ++ [b]) = bytesToNat xs * 256 + b := by
      rw [bytesToNat_append, List.length_singleton, Nat.pow_one, bytesToNat_cons, bytesToNat_nil,
          List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    rw [hlen, waystoneBigEndian_succ, hval]
    have hdiv : (bytesToNat xs * 256 + b) / 256 = bytesToNat xs := by omega
    have hmod : (bytesToNat xs * 256 + b) % 256 = b := by omega
    rw [hdiv, hmod, ih hxs_b]

lemma pow_520_eq : (2 : Nat) ^ 520 = 256 ^ 65 := by
  rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]

lemma pow_521_eq : (2 : Nat) ^ 521 = 2 * 256 ^ 65 := by
  rw [show (521 : Nat) = 520 + 1 by rfl, Nat.pow_succ', pow_520_eq]

lemma splitAt_eq : WaystoneWire.splitAt id Nat.pow = 2 ^ 520 := by
  unfold WaystoneWire.splitAt
  rfl

lemma waystoneLow_eq (x : Nat) : waystoneLow x = waystoneBigEndian 65 (x % 2 ^ 520) := by
  unfold waystoneLow WaystoneWire.low waystoneBigEndian
  rw [splitAt_eq]
  rfl

lemma waystoneLow_length (x : Nat) : (waystoneLow x).length = 65 := by
  rw [waystoneLow_eq]
  exact waystoneBigEndian_length 65 (x % 2 ^ 520)

lemma bytesToNat_waystoneLow (x : Nat) : bytesToNat (waystoneLow x) = x % 2 ^ 520 := by
  rw [waystoneLow_eq, bytesToNat_waystoneBigEndian, ← pow_520_eq, Nat.mod_mod]

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma list_append_eq {α : Type} (xs ys : List α) : List.append xs ys = xs ++ ys := rfl

lemma waystonePoint_eq (x y : Nat) :
    waystonePoint x y = (8 + 2 * (y % 2) + x / 2 ^ 520) :: waystoneLow x := by
  simp only [waystonePoint, WaystoneWire.point, WaystoneWire.pointHeader, waystoneLow,
    splitAt_eq, id_eq, list_append_eq, List.singleton_append,
    nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]

lemma waystonePoint_mod_two (x y : Nat) :
    waystonePoint x y = waystonePoint x (y % 2) := by
  simp [waystonePoint_eq]

lemma waystoneScalar_eq (s : Nat) :
    waystoneScalar s = (16 + 4 * (s / 2 ^ 520)) :: waystoneLow s := by
  simp only [waystoneScalar, WaystoneWire.scalar, WaystoneWire.scalarHeader, waystoneLow,
    splitAt_eq, id_eq, list_append_eq, List.singleton_append,
    nat_add_eq, nat_mul_eq, nat_div_eq]

lemma waystoneSignature_eq (rx ry s : Nat) :
    waystoneSignature rx ry s =
      ((8 + 2 * (ry % 2) + rx / 2 ^ 520) + (16 + 4 * (s / 2 ^ 520))) ::
        (waystoneLow rx ++ waystoneLow s) := by
  simp only [waystoneSignature, WaystoneWire.signature, WaystoneWire.pointHeader,
    WaystoneWire.scalarHeader, waystoneLow, splitAt_eq, id_eq, list_append_eq,
    List.singleton_append, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]

lemma waystoneSignature_mod_two (rx ry s : Nat) :
    waystoneSignature rx ry s = waystoneSignature rx (ry % 2) s := by
  simp [waystoneSignature_eq]

lemma array66_len (x : Array Std.U8 66#usize) : x.val.length = 66 := by
  simp [x.property]

lemma array67_len (x : Array Std.U8 67#usize) : x.val.length = 67 := by
  simp [x.property]

lemma array131_len (x : Array Std.U8 131#usize) : x.val.length = 131 := by
  simp [x.property]

lemma array66_decomp (x : Array Std.U8 66#usize) :
    bytesToNat (arrayBytes x) =
      (x.val[0]'(by rw [array66_len]; omega)).val * 2 ^ 520 +
        bytesToNat ((arrayBytes x).drop 1) := by
  have hxlen : (arrayBytes x).length = 66 := by simpa using arrayBytes_length x
  have hsplit : arrayBytes x = (x.val[0]'(by rw [array66_len]; omega)).val :: (arrayBytes x).drop 1 := by
    cases h : arrayBytes x with
    | nil => simp [h] at hxlen
    | cons hd tl =>
      have h0 := arrayBytes_getElem x 0 (by simp)
      simp [h] at h0; simp [h0]
  conv_lhs => rw [hsplit]
  rw [bytesToNat_cons, List.length_drop, hxlen, pow_520_eq]

lemma array66_drop1_lt (x : Array Std.U8 66#usize) :
    bytesToNat ((arrayBytes x).drop 1) < 2 ^ 520 := by
  have hxlen : (arrayBytes x).length = 66 := by simpa using arrayBytes_length x
  have h := bytesToNat_lt_pow ((arrayBytes x).drop 1)
    (fun v hv => arrayBytes_mem_lt x v (List.mem_of_mem_drop hv))
  simpa [hxlen, pow_520_eq] using h

lemma array66_div_mod (x : Array Std.U8 66#usize) :
    bytesToNat (arrayBytes x) / 2 ^ 520 = (x.val[0]'(by rw [array66_len]; omega)).val ∧
    bytesToNat (arrayBytes x) % 2 ^ 520 = bytesToNat ((arrayBytes x).drop 1) := by
  have hd := array66_decomp x
  have hlt := array66_drop1_lt x
  have hpos : 0 < 2 ^ 520 := Nat.pos_of_ne_zero (by positivity)
  set a := (x.val[0]'(by rw [array66_len]; omega)).val
  set b := bytesToNat ((arrayBytes x).drop 1)
  rw [hd]
  constructor
  · rw [Nat.mul_comm a (2 ^ 520), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [Nat.mul_comm a (2 ^ 520), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma array66_waystoneLow (x : Array Std.U8 66#usize) :
    waystoneLow (bytesToNat (arrayBytes x)) = (arrayBytes x).drop 1 := by
  rw [waystoneLow_eq, (array66_div_mod x).2]
  have hlen : ((arrayBytes x).drop 1).length = 65 := by simp [arrayBytes_length]
  have hbe := waystoneBigEndian_bytesToNat ((arrayBytes x).drop 1)
    (fun v hv => arrayBytes_mem_lt x v (List.mem_of_mem_drop hv))
  rwa [hlen] at hbe

lemma array66_mod_two (y : Array Std.U8 66#usize) :
    bytesToNat (arrayBytes y) % 2 =
      (y.val[65]'(by rw [array66_len]; omega)).val % 2 := by
  have hylen : (arrayBytes y).length = 66 := by simpa using arrayBytes_length y
  have hsplit : arrayBytes y = (arrayBytes y).take 65 ++ [(arrayBytes y)[65]'(by rw [hylen]; omega)] := by
    have := List.take_append_drop 65 (arrayBytes y)
    have hd : (arrayBytes y).drop 65 = [(arrayBytes y)[65]'(by rw [hylen]; omega)] := by
      rw [List.drop_eq_getElem_cons (by rw [hylen]; omega)]
      have hnil : (arrayBytes y).drop 66 = [] := List.drop_eq_nil_of_le (by omega)
      rw [hnil]
    rw [hd] at this
    exact this.symm
  conv_lhs => rw [hsplit]
  rw [bytesToNat_append, List.length_singleton, Nat.pow_one, bytesToNat_cons, bytesToNat_nil,
      List.length_nil, Nat.pow_zero, Nat.mul_one, Nat.add_zero, arrayBytes_getElem y 65 (by simp)]
  omega

lemma waystoneOrder_lt_pow521 : waystoneOrder < 2 ^ 521 := by
  unfold waystoneOrder; decide

lemma waystonePrime_lt_pow521 : waystonePrime < 2 ^ 521 := by
  rw [waystonePrime_eq]; omega

lemma div_pow520_lt_two {x : Nat} (hx : x < 2 ^ 521) : x / 2 ^ 520 < 2 := by
  have h521 : (2 : Nat) ^ 521 = 2 * 2 ^ 520 := by rw [pow_521_eq, pow_520_eq]
  have hpos : 0 < 2 ^ 520 := Nat.pos_of_ne_zero (by positivity)
  exact Nat.div_lt_of_lt_mul (by omega)

/-! ### Reusable `CoreModels` slice-range and `RangeInclusive` specs -/

lemma list_setSlice_eq {α : Type} (s s' : List α) (i e : Nat)
    (hi : i ≤ e) (he : e ≤ s.length) (hlen : s'.length = e - i) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop e := by
  dsimp only [List.setSlice!]
  have hmin : min s'.length (s.length - i) = e - i := by omega
  have htake : List.take (e - i) s' = s' := List.take_of_length_le (by omega)
  have hadd : i + (e - i) = e := by omega
  rw [hmin, htake, hadd]

@[spec]
theorem array_as_mut_slice_spec {T : Type} {N : Std.Usize} (arr : Array T N) :
    ⦃ ⌜ True ⌝ ⦄
    core.array.Array.as_mut_slice arr
    ⦃ ⇓ p => ⌜ p.1.val = arr.val ∧
      ∀ ss : Slice T, ss.val.length = N.val → (p.2 ss).val = ss.val ⌝ ⦄ := by
  mvcgen [core.array.Array.as_mut_slice, rust_primitives.slice.array_as_mut_slice,
    Array.to_slice_mut, Array.to_slice]
  exact ⟨by simp [Slice.from_val], fun ss hss => Array.from_slice_val arr ss hss⟩

@[spec]
theorem array_index_range_from_spec {T : Type} {N : Std.Usize} (arr : Array T N)
    (s : Std.Usize) (hs : s.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      arr { start := s }
    ⦃ ⇓ r => ⌜ r.val = arr.val.drop s.val ∧ r.val.length = N.val - s.val ⌝ ⦄ := by
  mvcgen [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice,
    -Slice.subslice_spec.mvcgen_spec, Slice.subslice]
  all_goals simp_all [Array.to_slice, List.slice]

@[spec]
theorem array_index_mut_range_from_spec {T : Type} {N : Std.Usize} (arr : Array T N)
    (s : Std.Usize) (hs : s.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      arr { start := s }
    ⦃ ⇓ p => ⌜ p.1.val = arr.val.drop s.val ∧ p.1.val.length = N.val - s.val ∧
      ∀ ss : Slice T, ss.val.length = N.val - s.val →
        (p.2 ss).val = arr.val.take s.val ++ ss.val ⌝ ⦄ := by
  mvcgen [core.Array.Insts.CoreOpsIndexIndexMut.index_mut, core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice_mut,
    -Slice.subslice_spec.mvcgen_spec, Slice.subslice, Array.to_slice_mut, Array.to_slice]
  · refine ⟨by simp [List.slice, arr.property], by simp [List.slice, arr.property], ?_⟩
    intro ss hss
    have hlen_set : (arr.val.setSlice! s.val ss.val).length = N.val := by
      simp [List.length_setSlice!, arr.property]
    rw [Array.from_slice_val arr _ (by simp [hlen_set])]
    simp only [Slice.from_val]
    rw [list_setSlice_eq arr.val ss.val s.val N.val hs (by rw [arr.property]) hss]
    rw [List.drop_eq_nil_of_le (by rw [arr.property]), List.append_nil]
  · exfalso; simp_all [arr.property]

@[spec]
theorem array_index_range_slice_spec {T : Type} {N : Std.Usize} (arr : Array T N)
    (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreOpsIndexIndex.index
      (core.Slice.Insts.CoreOpsIndexIndex
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      arr { start := s, «end» := e }
    ⦃ ⇓ r => ⌜ r.val = (arr.val.drop s.val).take (e.val - s.val) ∧
      r.val.length = e.val - s.val ⌝ ⦄ := by
  mvcgen [core.Array.Insts.CoreOpsIndexIndex.index, core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,
    core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice,
    -Slice.subslice_spec.mvcgen_spec, Slice.subslice]
  all_goals simp_all [Array.to_slice, List.slice, arr.property]
  omega

@[spec]
theorem array_index_mut_range_slice_spec {T : Type} {N : Std.Usize} (arr : Array T N)
    (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ N.val) :
    ⦃ ⌜ True ⌝ ⦄
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T))
      arr { start := s, «end» := e }
    ⦃ ⇓ p => ⌜ p.1.val = (arr.val.drop s.val).take (e.val - s.val) ∧
      p.1.val.length = e.val - s.val ∧
      ∀ ss : Slice T, ss.val.length = e.val - s.val →
        (p.2 ss).val = arr.val.take s.val ++ ss.val ++ arr.val.drop e.val ⌝ ⦄ := by
  mvcgen [core.Array.Insts.CoreOpsIndexIndexMut.index_mut, core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut,
    -Slice.subslice_spec.mvcgen_spec, Slice.subslice, Array.to_slice_mut, Array.to_slice]
  · refine ⟨by simp [List.slice], by simp [List.slice, arr.property]; omega, ?_⟩
    intro ss hss
    have hlen_set : (arr.val.setSlice! s.val ss.val).length = N.val := by
      simp [List.length_setSlice!, arr.property]
    rw [Array.from_slice_val arr _ (by simp [hlen_set])]
    simp only [Slice.from_val]
    exact list_setSlice_eq arr.val ss.val s.val e.val hse (by rw [arr.property]; exact he) hss
  · exfalso; simp_all [arr.property]

@[spec]
theorem range_inclusive_u8_contains_spec (lo hi x : Std.U8) :
    ⦃ ⌜ True ⌝ ⦄
    core.ops.range.RangeInclusive.contains
      core.U8.Insts.CoreCmpPartialOrdU8
      core.U8.Insts.CoreCmpPartialOrdU8
      core.U8.Insts.CoreCmpPartialOrdU8
      { start_ := lo, end_ := hi, exhausted := false } x
    ⦃ ⇓ b => ⌜ b = true ↔ lo.val ≤ x.val ∧ x.val ≤ hi.val ⌝ ⦄ := by
  mvcgen [core.ops.range.RangeInclusive.contains,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound,
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound,
    core.ops.range.after_start, core.ops.range.before_end, core.ops.range.bound_le,
    core.U8.Insts.CoreCmpPartialOrdU8, core.mkUPartialOrd]
  all_goals
    cases h1 : compare lo.val x.val <;> cases h2 : compare x.val hi.val <;>
      simp_all [Nat.compare_eq_lt, Nat.compare_eq_gt] <;> omega

/-! ### Bit-level `U8` header arithmetic lemmas (pure kernel `decide`, zero SAT axioms) -/

private lemma bv8_and_one_toNat (b : BitVec 8) : (b &&& 1#8).toNat = b.toNat % 2 := by
  have : ∀ x : BitVec 8, (x &&& 1#8).toNat = x.toNat % 2 := by decide
  exact this b

private lemma bv8_point_header (x0 y65 : BitVec 8) (hx : x0.toNat < 2) :
    ((8#8 ||| ((y65 &&& 1#8) <<< 1)) ||| (x0 &&& 1#8)).toNat =
      8 + 2 * (y65.toNat % 2) + x0.toNat := by
  have hy_val : (y65 &&& 1#8).toNat = y65.toNat % 2 := bv8_and_one_toNat y65
  have hy_lt : y65.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
  have hall : ∀ a b : Fin 2,
      ((8#8 ||| (BitVec.ofNat 8 b.val <<< 1)) ||| (BitVec.ofNat 8 a.val &&& 1#8)).toNat =
        8 + 2 * b.val + a.val := by decide
  have hx_eq : x0 = BitVec.ofNat 8 x0.toNat := by simp
  have hy_eq : (y65 &&& 1#8) = BitVec.ofNat 8 (y65.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq; rw [hy_val, BitVec.toNat_ofNat]; omega
  have hspec := hall ⟨x0.toNat, hx⟩ ⟨y65.toNat % 2, hy_lt⟩
  simpa [← hx_eq, ← hy_eq] using hspec

private lemma bv8_point_decode (h : BitVec 8) (hlo : 8 ≤ h.toNat) (hhi : h.toNat ≤ 11) :
    (h &&& 1#8).toNat < 2 ∧
    ((h >>> 1) &&& 1#8).toNat < 2 ∧
    (2#8 ||| ((h >>> 1) &&& 1#8)).toNat = 2 + ((h >>> 1) &&& 1#8).toNat ∧
    h.toNat = 8 + 2 * ((h >>> 1) &&& 1#8).toNat + (h &&& 1#8).toNat := by
  have hall : ∀ x : BitVec 8, 8 ≤ x.toNat → x.toNat ≤ 11 →
      (x &&& 1#8).toNat < 2 ∧
      ((x >>> 1) &&& 1#8).toNat < 2 ∧
      (2#8 ||| ((x >>> 1) &&& 1#8)).toNat = 2 + ((x >>> 1) &&& 1#8).toNat ∧
      x.toNat = 8 + 2 * ((x >>> 1) &&& 1#8).toNat + (x &&& 1#8).toNat := by decide
  exact hall h hlo hhi

private lemma bv8_sec1_header (y65 : BitVec 8) :
    (2#8 ||| (y65 &&& 1#8)).toNat = 2 + y65.toNat % 2 := by
  have hall : ∀ x : BitVec 8, (2#8 ||| (x &&& 1#8)).toNat = 2 + x.toNat % 2 := by decide
  exact hall y65

private lemma bv8_secret_header (r0 : BitVec 8) (hr : r0.toNat < 2) :
    (16#8 ||| ((r0 &&& 1#8) <<< 2)).toNat = 16 + 4 * r0.toNat := by
  have hall : ∀ x : BitVec 8, x.toNat < 2 →
      (16#8 ||| ((x &&& 1#8) <<< 2)).toNat = 16 + 4 * x.toNat := by decide
  exact hall r0 hr

private lemma bv8_secret_decode (h : BitVec 8) :
    ((h &&& ~~~4#8) = 16#8 ↔ h.toNat = 16 ∨ h.toNat = 20) ∧
    (((h &&& ~~~4#8) = 16#8) →
      ((h >>> 2) &&& 1#8).toNat < 2 ∧
      h.toNat = 16 + 4 * ((h >>> 2) &&& 1#8).toNat) := by
  have hall : ∀ x : BitVec 8,
      ((x &&& ~~~4#8) = 16#8 ↔ x.toNat = 16 ∨ x.toNat = 20) ∧
      (((x &&& ~~~4#8) = 16#8) →
        ((x >>> 2) &&& 1#8).toNat < 2 ∧
        x.toNat = 16 + 4 * ((x >>> 2) &&& 1#8).toNat) := by decide
  exact hall h

private lemma bv8_sig_encode (rh s0 : BitVec 8)
    (hrlo : 8 ≤ rh.toNat) (hrhi : rh.toNat ≤ 11) (hs : s0.toNat < 2) :
    ((rh ||| 16#8) ||| ((s0 &&& 1#8) <<< 2)).toNat = rh.toNat + (16 + 4 * s0.toNat) := by
  have hall : ∀ r : Fin 4, ∀ s : Fin 2,
      ((BitVec.ofNat 8 (8 + r.val) ||| 16#8) ||| ((BitVec.ofNat 8 s.val &&& 1#8) <<< 2)).toNat =
        (8 + r.val) + (16 + 4 * s.val) := by decide
  have hspec := hall ⟨rh.toNat - 8, by omega⟩ ⟨s0.toNat, hs⟩
  have hrh : BitVec.ofNat 8 (8 + (rh.toNat - 8)) = rh := by
    rw [show 8 + (rh.toNat - 8) = rh.toNat by omega]; simp
  have hs0 : BitVec.ofNat 8 s0.toNat = s0 := by simp
  rw [hrh, hs0, show 8 + (rh.toNat - 8) = rh.toNat by omega] at hspec
  exact hspec

private lemma bv8_sig_decode (h : BitVec 8) :
    ((h &&& ~~~7#8) = 24#8 ↔ 24 ≤ h.toNat ∧ h.toNat ≤ 31) ∧
    (((h &&& ~~~7#8) = 24#8) →
      (h &&& 1#8).toNat < 2 ∧
      ((h >>> 1) &&& 1#8).toNat < 2 ∧
      ((h >>> 2) &&& 1#8).toNat < 2 ∧
      (h &&& 11#8).toNat = 8 + 2 * ((h >>> 1) &&& 1#8).toNat + (h &&& 1#8).toNat ∧
      h.toNat = (8 + 2 * ((h >>> 1) &&& 1#8).toNat + (h &&& 1#8).toNat) +
        (16 + 4 * ((h >>> 2) &&& 1#8).toNat)) := by
  have hall : ∀ x : BitVec 8,
      ((x &&& ~~~7#8) = 24#8 ↔ 24 ≤ x.toNat ∧ x.toNat ≤ 31) ∧
      (((x &&& ~~~7#8) = 24#8) →
        (x &&& 1#8).toNat < 2 ∧
        ((x >>> 1) &&& 1#8).toNat < 2 ∧
        ((x >>> 2) &&& 1#8).toNat < 2 ∧
        (x &&& 11#8).toNat = 8 + 2 * ((x >>> 1) &&& 1#8).toNat + (x &&& 1#8).toNat ∧
        x.toNat = (8 + 2 * ((x >>> 1) &&& 1#8).toNat + (x &&& 1#8).toNat) +
          (16 + 4 * ((x >>> 2) &&& 1#8).toNat)) := by decide
  exact hall h

/-! ## Wire codec equivalence theorems (Theorems 4–7) -/

private lemma array_set0_take1 {N : Std.Usize} (hN : 1 ≤ N.val) (a : Array Std.U8 N) (v : Std.U8) :
    (a.set 0#usize v).val.take 1 = [v] := by
  have hlen : (a.set 0#usize v).val.length = N.val := (a.set 0#usize v).property
  cases h : (a.set 0#usize v).val with
  | nil => rw [h] at hlen; simp at hlen; omega
  | cons hd tl =>
    have h0 : hd = v := by
      have := congrArg (fun l => l[0]?) h
      simp [List.getElem?_set] at this
      exact this.2.symm
    simp [h0]

private lemma arrayBytes_split_head {N : Std.Usize} (hN : 1 ≤ N.val) (a : Array Std.U8 N) :
    arrayBytes a = (a.val[0]'(by rw [a.property]; omega)).val :: (arrayBytes a).drop 1 := by
  cases hc : arrayBytes a with
  | nil => have := arrayBytes_length a; simp [hc] at this; omega
  | cons hd tl =>
    have h0 := arrayBytes_getElem a 0 (by omega)
    simp [hc] at h0; simp [h0]

/-- Theorem 4: `wire::encode_point` produces the exact 66-byte `WaystoneWire.point` encoding. -/
@[spec]
theorem encode_point_spec (x y : Array Std.U8 66#usize)
    (hx : bytesToNat (arrayBytes x) < 2 ^ 521) :
    ⦃ ⌜ True ⌝ ⦄
    wire.encode_point x y
    ⦃ ⇓ out => ⌜ arrayBytes out =
        waystonePoint (bytesToNat (arrayBytes x)) (bytesToNat (arrayBytes y)) ⌝ ⦄ := by
  have hx0_lt : (x.val[0]'(by rw [array66_len]; omega)).val < 2 := by
    rw [← (array66_div_mod x).1]
    exact div_pow520_lt_two hx
  mvcgen [wire.encode_point]
  all_goals try (exfalso; rename_i h_oob; simp [Array.property] at h_oob; done)
  · -- copy_from_slice length
    rename_i _ _ _ _ _ _ _ _ _ _ _ hp1 _ hs1
    rw [hp1.2.1, hs1.2]
  · -- main postcondition
    rename_i out0 _ rx0 _ ry65 _ rsh _ hrsh_bv _ p1 hp1 s1 hs1 s2 hs2
    have hback := hp1.2.2 s1 hs1.2
    have htake : (out0.set 0#usize ((8#u8 ||| rsh) ||| (rx0 &&& 1#u8))).val.take (1#usize).val =
        [(8#u8 ||| rsh) ||| (rx0 &&& 1#u8)] := array_set0_take1 (by decide) out0 _
    rw [htake, List.singleton_append, hs1.1] at hback
    rw [waystonePoint_eq, array66_waystoneLow x, (array66_div_mod x).1, array66_mod_two y, hs2]
    unfold arrayBytes
    rw [hback, List.map_cons, List.map_drop, show (1#usize).val = 1 by decide]
    apply congrArg (· :: (x.val.map (fun b => b.val)).drop 1)
    have hrx0 : rx0 = x.val[0]'(by rw [array66_len]; omega) := by grind
    have hry65 : ry65 = y.val[65]'(by rw [array66_len]; omega) := by grind
    have hrsh_eq : rsh.bv = (ry65.bv &&& 1#8) <<< 1 := by
      simpa [show (1#i32).toNat = 1 by decide] using hrsh_bv
    change (((8#u8 ||| rsh) ||| (rx0 &&& 1#u8)).bv).toNat = _
    simp only [UScalar.bv_or, UScalar.bv_and, hrsh_eq, hrx0, hry65]
    exact bv8_point_header _ _ hx0_lt

/-- Theorem 5a: `wire::typed_point_to_sec1` accepts `bytes` iff `bytes` is `WaystoneWire.point x y`
    for some canonical `x < WaystoneWire.prime`, returning the corresponding 67-byte SEC 1 point. -/
@[spec]
theorem typed_point_to_sec1_spec (bytes : Array Std.U8 66#usize) :
    ⦃ ⌜ True ⌝ ⦄
    wire.typed_point_to_sec1 bytes
    ⦃ ⇓ r => ⌜
      match r with
      | .Ok sec =>
        ∃ x yBit, x < waystonePrime ∧ yBit < 2 ∧
          arrayBytes bytes = waystonePoint x yBit ∧
          arrayBytes sec = (2 + yBit) :: (x / 2 ^ 520) :: waystoneLow x
      | .Err e =>
        e = Error.Point ∧
        ¬ ∃ x y, x < waystonePrime ∧ arrayBytes bytes = waystonePoint x y ⌝ ⦄ := by
  have hblen : bytes.val.length = 66 := array66_len bytes
  mvcgen [wire.typed_point_to_sec1, core.ops.range.RangeInclusive.new]
  all_goals try (exfalso; rename_i h_oob; simp [Array.property] at h_oob; done)
  case vc3.h =>
    rename_i _ _ _ _ _ _ _ _ hp1 _ hs1
    rw [hp1.2.1, hs1.2]
  case vc5.h =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2
    rw [hp2.2.1]; simp [Array.to_slice, Array.property]
  case vc6 =>
    -- Ok branch
    rename_i h hh b hb_true hb x0 hx0 p1 hp1 s1 hs1 s2 x2 hs2 b1 hb1_true hb1
      sec0 hsec0 shr hshr_val hshr_bv hsh_lt p2 hp2 s4 sec2 hs4
    have hh_eq : h = bytes.val[0]'(by omega) := by grind
    have hhi : 8 ≤ h.val ∧ h.val ≤ 11 := hb.1 hb_true
    have hbv := bv8_point_decode h.bv hhi.1 hhi.2
    have hx2_val : x2.val = (h &&& 1#u8) :: bytes.val.drop 1 := by
      have hback := hp1.2.2 s1 hs1.2
      have htake : (x0.set 0#usize (h &&& 1#u8)).val.take (1#usize).val = [h &&& 1#u8] :=
        array_set0_take1 (by decide) x0 _
      rw [htake, List.singleton_append, hs1.1, show (1#usize).val = 1 by decide] at hback
      rw [show x2 = p1.2 s1 by rw [← hs2]]
      exact hback
    have hx2_lt : bytesToNat (arrayBytes x2) < waystonePrime := hb1.1 hb1_true
    have hx2_0 : (x2.val[0]'(by rw [array66_len]; omega)).val = (h &&& 1#u8).val := by
      simp [hx2_val]
    have hx2_low : waystoneLow (bytesToNat (arrayBytes x2)) = (arrayBytes bytes).drop 1 := by
      rw [array66_waystoneLow x2]
      simp [arrayBytes, hx2_val]
    have hsec2_val : sec2.val = (2#u8 ||| (shr &&& 1#u8)) :: x2.val := by
      have hback := hp2.2.2 x2.to_slice (by simp [Array.to_slice, x2.property])
      have htake : (sec0.set 0#usize (2#u8 ||| (shr &&& 1#u8))).val.take (1#usize).val =
          [2#u8 ||| (shr &&& 1#u8)] := array_set0_take1 (by decide) sec0 _
      rw [htake, List.singleton_append] at hback
      rw [show sec2 = p2.2 x2.to_slice by rw [← hs4]]
      simpa [Array.to_slice, Slice.from_val] using hback
    have hbytes_split : arrayBytes bytes = h.val :: (arrayBytes bytes).drop 1 := by
      simpa [hh_eq] using arrayBytes_split_head (by decide) bytes
    set yBit := ((h.bv >>> 1) &&& 1#8).toNat
    refine ⟨bytesToNat (arrayBytes x2), yBit, hx2_lt, hbv.2.1, ?_, ?_⟩
    · rw [waystonePoint_eq, (array66_div_mod x2).1, hx2_0, hx2_low, Nat.mod_eq_of_lt hbv.2.1, hbytes_split]
      apply congrArg (· :: (arrayBytes bytes).drop 1)
      exact hbv.2.2.2
    · rw [(array66_div_mod x2).1, hx2_0, hx2_low]
      simp only [arrayBytes, hsec2_val, hx2_val, List.map_cons, List.map_drop]
      apply congrArg (· :: (h &&& 1#u8).val :: (bytes.val.map (fun b => b.val)).drop 1)
      have hshr_eq : shr.bv = h.bv >>> 1 := by
        simpa [show (1#i32).toNat = 1 by decide] using hshr_bv
      change ((2#u8 ||| (shr &&& 1#u8)).bv).toNat = 2 + yBit
      simp only [UScalar.bv_or, UScalar.bv_and, hshr_eq]
      exact hbv.2.2.1
  case vc10 =>
    -- canonical_field failed branch
    rename_i h hh b hb_true hb x0 hx0 p1 hp1 s1 hs1 s2 x2 hs2 b1 hb1_false hb1
    refine ⟨trivial, ?_⟩
    rintro ⟨x, y, hx_lt, heq⟩
    have hh_eq : h = bytes.val[0]'(by omega) := by grind
    have hhi : 8 ≤ h.val ∧ h.val ≤ 11 := hb.1 hb_true
    have hbv := bv8_point_decode h.bv hhi.1 hhi.2
    have hx2_val : x2.val = (h &&& 1#u8) :: bytes.val.drop 1 := by
      have hback := hp1.2.2 s1 hs1.2
      have htake : (x0.set 0#usize (h &&& 1#u8)).val.take (1#usize).val = [h &&& 1#u8] :=
        array_set0_take1 (by decide) x0 _
      rw [htake, List.singleton_append, hs1.1, show (1#usize).val = 1 by decide] at hback
      rw [show x2 = p1.2 s1 by rw [← hs2]]
      exact hback
    have hbytes_split : arrayBytes bytes = h.val :: (arrayBytes bytes).drop 1 := by
      simpa [hh_eq] using arrayBytes_split_head (by decide) bytes
    rw [waystonePoint_eq, hbytes_split] at heq
    injection heq with hhd htl
    have hx_div_lt : x / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hx_lt waystonePrime_lt_pow521)
    have hbit : (h &&& 1#u8).val = x / 2 ^ 520 := by
      have h0 : h.val = h.bv.toNat := rfl
      have h1 := hbv.2.2.2
      have h2 := hbv.1
      have h3 := hbv.2.1
      change (h.bv &&& 1#8).toNat = x / 2 ^ 520
      omega
    have hx2_eq : bytesToNat (arrayBytes x2) = x := by
      rw [array66_decomp x2]
      have hx0_v : (x2.val[0]'(by rw [array66_len]; omega)).val = x / 2 ^ 520 := by
        simp [hx2_val, hbit]
      have hxd : (arrayBytes x2).drop 1 = waystoneLow x := by
        simpa [arrayBytes, hx2_val, List.map_drop] using htl
      rw [hx0_v, hxd, bytesToNat_waystoneLow, Nat.mul_comm, Nat.div_add_mod]
    exact hb1_false (hb1.2 (hx2_eq ▸ hx_lt))
  case vc12 =>
    -- header out of range branch
    rename_i h hh b hb_false hb
    refine ⟨trivial, ?_⟩
    rintro ⟨x, y, hx_lt, heq⟩
    have hh_eq : h = bytes.val[0]'(by omega) := by grind
    have hbytes_split : arrayBytes bytes = h.val :: (arrayBytes bytes).drop 1 := by
      simpa [hh_eq] using arrayBytes_split_head (by decide) bytes
    rw [waystonePoint_eq, hbytes_split] at heq
    injection heq with hhd _
    have hx_div_lt : x / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hx_lt waystonePrime_lt_pow521)
    exact hb_false (hb.2 ⟨by simp; omega, by simp; omega⟩)

/-- Theorem 5b: `wire::encode_sec1` produces `(2 + y % 2) :: arrayBytes x`. -/
@[spec]
theorem encode_sec1_spec (x y : Array Std.U8 66#usize) :
    ⦃ ⌜ True ⌝ ⦄
    wire.encode_sec1 x y
    ⦃ ⇓ sec => ⌜ arrayBytes sec = (2 + bytesToNat (arrayBytes y) % 2) :: arrayBytes x ⌝ ⦄ := by
  mvcgen [wire.encode_sec1]
  all_goals try (exfalso; rename_i h_oob; simp [Array.property] at h_oob; done)
  · -- copy_from_slice length
    rename_i _ _ _ _ _ hp1
    rw [hp1.2.1]; simp [Array.to_slice, x.property]
  · rename_i sec0 _ ry65 hry65 p1 hp1 s1 hs1
    have hback := hp1.2.2 x.to_slice (by simp [Array.to_slice, x.property])
    have htake : (sec0.set 0#usize (2#u8 ||| (ry65 &&& 1#u8))).val.take (1#usize).val =
        [2#u8 ||| (ry65 &&& 1#u8)] := array_set0_take1 (by decide) sec0 _
    rw [htake, List.singleton_append] at hback
    rw [hs1, array66_mod_two y]
    unfold arrayBytes
    rw [hback, Array.to_slice, Slice.from_val, List.map_cons]
    apply congrArg (· :: x.val.map (fun b => b.val))
    have hry65_eq : ry65 = y.val[65]'(by rw [array66_len]; omega) := by grind
    rw [hry65_eq]
    change ((2#u8 ||| (y.val[65]'(by rw [array66_len]; omega) &&& 1#u8)).bv).toNat = _
    simp only [UScalar.bv_or, UScalar.bv_and]
    exact bv8_sec1_header _

/-- Theorem 5c: `wire::validate_sec1_header` accepts `sec` iff byte 0 is `0x02`/`0x03` and
    bytes `1..67` encode a canonical field coordinate `< WaystoneWire.prime`. -/
@[spec]
theorem validate_sec1_header_spec (sec : Array Std.U8 67#usize) :
    ⦃ ⌜ True ⌝ ⦄
    wire.validate_sec1_header sec
    ⦃ ⇓ r => ⌜
      (r = .Ok () ↔
        ((sec.val[0]'(by rw [array67_len]; omega)).val = 2 ∨
         (sec.val[0]'(by rw [array67_len]; omega)).val = 3) ∧
        bytesToNat ((arrayBytes sec).drop 1) < waystonePrime) ⌝ ⦄ := by
  have hslen : sec.val.length = 67 := array67_len sec
  have hgt_not_lt : ∀ (h : 1 < (sec.val[1]'(by omega)).val),
      ¬ bytesToNat ((arrayBytes sec).drop 1) < waystonePrime := by
    intro h1_gt hlt
    have hdrop_split : (arrayBytes sec).drop 1 = (sec.val[1]'(by omega)).val :: (arrayBytes sec).drop 2 := by
      rw [List.drop_eq_getElem_cons (by rw [arrayBytes_length]; simp), arrayBytes_getElem sec 1 (by simp)]
    rw [hdrop_split, bytesToNat_cons, List.length_drop, arrayBytes_length, waystonePrime_eq_pow256] at hlt
    have hge : 2 ≤ (sec.val[1]'(by omega)).val := by omega
    have := Nat.mul_le_mul_right (256 ^ 65) hge
    simp at hlt; omega
  mvcgen [wire.validate_sec1_header]
  all_goals try (first | (exfalso; rename_i h_oob; simp [Array.property] at h_oob; done) | (exfalso; rename_i h_oob _; simp [Array.property] at h_oob; done))
  case vc3.h | vc10.h =>
    rename_i _ _ _ _ _ _ _ _ _ hp1 _ hs1 _
    rw [hp1.1, hs1.2]; simp [Array.property]
  case vc1.hQ | vc8.hQ =>
    rename_i _ _ _ h1 hh1 h1_gt _
    have h1_eq : h1 = sec.val[1]'(by omega) := by
      rcases hh1 with ⟨_, h⟩; simpa using h
    have h1_gt' : 1 < h1.val := by
      have : (1#u8).val < h1.val := by simpa [UScalar.lt_equiv] using h1_gt
      simpa using this
    have := hgt_not_lt (by rw [← h1_eq]; exact h1_gt')
    constructor
    · intro h; cases h
    · rintro ⟨_, hlt⟩; exact False.elim (this hlt)
  case vc4 | vc11 =>
    rename_i h0 hh0 heq h1 hh1 _ x0 _ p1 hp1 s1 hs1 s2 x1 hs2 b1 hb1_true hb1 _
    have hx1_val : x1.val = sec.val.drop 1 := by
      have hback := hp1.2 s1 (by simpa using hs1.2)
      rw [hs1.1, show (1#usize).val = 1 by decide] at hback
      rw [show x1 = p1.2 s1 by rw [← hs2]]
      exact hback
    have hlt : bytesToNat ((arrayBytes sec).drop 1) < waystonePrime := by
      have := hb1.1 hb1_true
      simpa [arrayBytes, hx1_val, List.map_drop] using this
    have h0_eq : h0 = sec.val[0]'(by omega) := by
      rcases hh0 with ⟨_, h⟩; simpa using h
    exact ⟨fun _ => ⟨by rw [← h0_eq, heq]; first | exact Or.inl rfl | exact Or.inr rfl, hlt⟩,
           fun _ => trivial⟩
  case vc5 | vc12 =>
    rename_i h0 hh0 _ h1 hh1 _ x0 _ p1 hp1 s1 hs1 s2 x1 hs2 b1 hb1_false hb1 _
    have hx1_val : x1.val = sec.val.drop 1 := by
      have hback := hp1.2 s1 (by simpa using hs1.2)
      rw [hs1.1, show (1#usize).val = 1 by decide] at hback
      rw [show x1 = p1.2 s1 by rw [← hs2]]
      exact hback
    constructor
    · intro h; cases h
    · rintro ⟨_, hlt⟩
      exact False.elim (hb1_false (hb1.2 (by simpa [arrayBytes, hx1_val, List.map_drop] using hlt)))
  case vc21.hQ =>
    rename_i h0 hh0 x3 hne2 hne3 heqx _
    have h0_eq : x3 = sec.val[0]'(by omega) := by
      rcases hh0 with ⟨_, h⟩; rw [← heqx]; simpa using h
    constructor
    · intro h; cases h
    · rintro ⟨h2 | h3, _⟩
      · exact False.elim (hne2 (UScalar.eq_of_val_eq (by rw [h0_eq, h2]; decide)))
      · exact False.elim (hne3 (UScalar.eq_of_val_eq (by rw [h0_eq, h3]; decide)))

/-- Theorem 6a: `wire::encode_secret` produces the exact 66-byte `WaystoneWire.scalar` encoding. -/
@[spec]
theorem encode_secret_spec (raw : Array Std.U8 66#usize)
    (hraw : bytesToNat (arrayBytes raw) < 2 ^ 521) :
    ⦃ ⌜ True ⌝ ⦄
    wire.encode_secret raw
    ⦃ ⇓ out => ⌜ arrayBytes out = waystoneScalar (bytesToNat (arrayBytes raw)) ⌝ ⦄ := by
  have hr0_lt : (raw.val[0]'(by rw [array66_len]; omega)).val < 2 := by
    rw [← (array66_div_mod raw).1]
    exact div_pow520_lt_two hraw
  mvcgen [wire.encode_secret]
  all_goals try (exfalso; rename_i h_oob; simp [Array.property] at h_oob; done)
  · -- copy_from_slice length
    rename_i _ _ _ _ _ _ _ _ _ hp1 _ hs1
    rw [hp1.2.1, hs1.2]
  · rename_i out0 _ r0 _ rsh _ hrsh_bv _ p1 hp1 s1 hs1 s2 hs2
    have hback := hp1.2.2 s1 hs1.2
    have htake : (out0.set 0#usize (16#u8 ||| rsh)).val.take (1#usize).val =
        [16#u8 ||| rsh] := array_set0_take1 (by decide) out0 _
    rw [htake, List.singleton_append, hs1.1] at hback
    rw [hs2]
    rw [waystoneScalar_eq, array66_waystoneLow raw, (array66_div_mod raw).1]
    unfold arrayBytes
    rw [hback, List.map_cons, List.map_drop, show (1#usize).val = 1 by decide]
    apply congrArg (· :: (raw.val.map (fun b => b.val)).drop 1)
    have hr0_eq : r0 = raw.val[0]'(by rw [array66_len]; omega) := by grind
    have hrsh_eq : rsh.bv = (r0.bv &&& 1#8) <<< 2 := by
      simpa [show (2#i32).toNat = 2 by decide] using hrsh_bv
    change ((16#u8 ||| rsh).bv).toNat = _
    simp only [UScalar.bv_or, hrsh_eq, hr0_eq]
    exact bv8_secret_header _ hr0_lt

/-- Theorem 6b: `wire::decode_secret` accepts `bytes` iff `bytes = WaystoneWire.scalar d`
    for some `0 < d < WaystoneWire.order`, returning `raw` with `bytesToNat raw = d`. -/
@[spec]
theorem decode_secret_spec (bytes : Array Std.U8 66#usize) :
    ⦃ ⌜ True ⌝ ⦄
    wire.decode_secret bytes
    ⦃ ⇓ r => ⌜
      match r with
      | .Ok raw =>
        0 < bytesToNat (arrayBytes raw) ∧
        bytesToNat (arrayBytes raw) < waystoneOrder ∧
        arrayBytes bytes = waystoneScalar (bytesToNat (arrayBytes raw))
      | .Err e =>
        e = Error.Scalar ∧
        ¬ ∃ d, 0 < d ∧ d < waystoneOrder ∧ arrayBytes bytes = waystoneScalar d ⌝ ⦄ := by
  have hblen : bytes.val.length = 66 := array66_len bytes
  mvcgen [wire.decode_secret, core.hint.black_box]
  all_goals try (exfalso; rename_i h_oob; simp [Array.property] at h_oob; done)
  case vc3.h =>
    rename_i _ _ _ _ _ _ _ _ _ _ _ hp1 _ hs1
    rw [hp1.2.1, hs1.2]
  case vc4 =>
    -- Ok branch
    rename_i h hh hok hhok raw0 hraw0 shr hshr_val hshr_bv hsh_lt p1 hp1 s1 hs1 s2 raw2 hs2
      vs hvs sok hsok hvalid
    have hh_eq : h = bytes.val[0]'(by omega) := by grind
    have hbv := bv8_secret_decode h.bv
    have hhok_eq : hok = (if (h &&& ~~~4#u8) = 16#u8 then 1#u8 else 0#u8) := by
      by_cases hc : (h &&& ~~~4#u8) = 16#u8
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
    have hsok_eq : sok = (if vs = true then 1#u8 else 0#u8) := by
      cases vs
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
    have hboth : (h &&& ~~~4#u8) = 16#u8 ∧ vs = true := by
      rw [hhok_eq, hsok_eq] at hvalid
      by_cases hc : (h &&& ~~~4#u8) = 16#u8 <;> cases vs <;> simp_all
    have hbv_eq : (h.bv &&& ~~~4#8) = 16#8 := by
      simpa using congrArg (fun u => u.bv) hboth.1
    have hdec := hbv.2 hbv_eq
    have hraw2_val : raw2.val = (shr &&& 1#u8) :: bytes.val.drop 1 := by
      have hback := hp1.2.2 s1 hs1.2
      have htake : (raw0.set 0#usize (shr &&& 1#u8)).val.take (1#usize).val = [shr &&& 1#u8] :=
        array_set0_take1 (by decide) raw0 _
      rw [htake, List.singleton_append, hs1.1, show (1#usize).val = 1 by decide] at hback
      rw [show raw2 = p1.2 s1 by rw [← hs2]]
      exact hback
    have hbytes_split : arrayBytes bytes = h.val :: (arrayBytes bytes).drop 1 := by
      simpa [hh_eq] using arrayBytes_split_head (by decide) bytes
    have hrange := hvs.1 hboth.2
    refine ⟨hrange.1, hrange.2, ?_⟩
    rw [waystoneScalar_eq, (array66_div_mod raw2).1, array66_waystoneLow raw2, hbytes_split]
    simp only [arrayBytes, hraw2_val, List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_drop]
    apply congrArg (· :: (bytes.val.map (fun b => b.val)).drop 1)
    have hshr_eq : shr.bv = h.bv >>> 2 := by
      simpa [show (2#i32).toNat = 2 by decide] using hshr_bv
    change h.bv.toNat = 16 + 4 * ((shr &&& 1#u8).bv).toNat
    simp only [UScalar.bv_and, hshr_eq]
    exact hdec.2
  case vc5 =>
    -- Err branch
    rename_i h hh hok hhok raw0 hraw0 shr hshr_val hshr_bv hsh_lt p1 hp1 s1 hs1 s2 raw2 hs2
      vs hvs sok hsok hinvalid
    refine ⟨trivial, ?_⟩
    rintro ⟨d, hd0, hdn, heq⟩
    have hh_eq : h = bytes.val[0]'(by omega) := by grind
    have hbv := bv8_secret_decode h.bv
    have hhok_eq : hok = (if (h &&& ~~~4#u8) = 16#u8 then 1#u8 else 0#u8) := by
      by_cases hc : (h &&& ~~~4#u8) = 16#u8
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
    have hsok_eq : sok = (if vs = true then 1#u8 else 0#u8) := by
      cases vs
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
      · simp; exact UScalar.eq_of_val_eq (by simp_all)
    have hbytes_split : arrayBytes bytes = h.val :: (arrayBytes bytes).drop 1 := by
      simpa [hh_eq] using arrayBytes_split_head (by decide) bytes
    rw [waystoneScalar_eq, hbytes_split] at heq
    injection heq with hhd htl
    have hd_div_lt : d / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hdn waystoneOrder_lt_pow521)
    have hbv_eq : (h.bv &&& ~~~4#8) = 16#8 := hbv.1.2 (by change h.val = 16 ∨ h.val = 20; omega)
    have hh_ok : (h &&& ~~~4#u8) = 16#u8 := UScalar.eq_of_val_eq (by
      change ((h &&& ~~~4#u8).bv).toNat = (16#u8).bv.toNat
      simpa using congrArg BitVec.toNat hbv_eq)
    have hdec := hbv.2 hbv_eq
    have hraw2_val : raw2.val = (shr &&& 1#u8) :: bytes.val.drop 1 := by
      have hback := hp1.2.2 s1 hs1.2
      have htake : (raw0.set 0#usize (shr &&& 1#u8)).val.take (1#usize).val = [shr &&& 1#u8] :=
        array_set0_take1 (by decide) raw0 _
      rw [htake, List.singleton_append, hs1.1, show (1#usize).val = 1 by decide] at hback
      rw [show raw2 = p1.2 s1 by rw [← hs2]]
      exact hback
    have hraw_eq : bytesToNat (arrayBytes raw2) = d := by
      rw [array66_decomp raw2]
      have hr0_v : (raw2.val[0]'(by rw [array66_len]; omega)).val = d / 2 ^ 520 := by
        simp only [hraw2_val, List.getElem_cons_zero]
        have hshr_eq : shr.bv = h.bv >>> 2 := by
          simpa [show (2#i32).toNat = 2 by decide] using hshr_bv
        change ((shr &&& 1#u8).bv).toNat = d / 2 ^ 520
        simp only [UScalar.bv_and, hshr_eq]
        change ((h.bv >>> 2) &&& 1#8).toNat = d / 2 ^ 520
        have h0 : h.val = h.bv.toNat := rfl
        have := hdec.2
        omega
      have hrd : (arrayBytes raw2).drop 1 = waystoneLow d := by
        simpa [arrayBytes, hraw2_val, List.map_drop] using htl
      rw [hr0_v, hrd, bytesToNat_waystoneLow, Nat.mul_comm, Nat.div_add_mod]
    have hvs_true : vs = true := hvs.2 ⟨hraw_eq ▸ hd0, hraw_eq ▸ hdn⟩
    rw [hhok_eq, hsok_eq, hh_ok, hvs_true] at hinvalid
    simp at hinvalid

/-- Theorem 7a: `wire::encode_signature` produces the exact 131-byte `WaystoneWire.signature`. -/
@[spec]
theorem encode_signature_spec (r_typed s_raw : Array Std.U8 66#usize)
    (rx ry : Nat) (hrx : rx < 2 ^ 521)
    (hr : arrayBytes r_typed = waystonePoint rx ry)
    (hs : bytesToNat (arrayBytes s_raw) < 2 ^ 521) :
    ⦃ ⌜ True ⌝ ⦄
    wire.encode_signature r_typed s_raw
    ⦃ ⇓ sig => ⌜ arrayBytes sig = waystoneSignature rx ry (bytesToNat (arrayBytes s_raw)) ⌝ ⦄ := by
  have hs0_lt : (s_raw.val[0]'(by rw [array66_len]; omega)).val < 2 := by
    rw [← (array66_div_mod s_raw).1]
    exact div_pow520_lt_two hs
  have hr_len : r_typed.val.length = 66 := array66_len r_typed
  have hr_split : arrayBytes r_typed = (r_typed.val[0]'(by omega)).val :: (arrayBytes r_typed).drop 1 :=
    arrayBytes_split_head (by decide) r_typed
  have hr0_val : (r_typed.val[0]'(by omega)).val = 8 + 2 * (ry % 2) + rx / 2 ^ 520 := by
    rw [hr_split, waystonePoint_eq] at hr
    injection hr
  have hr_drop : (arrayBytes r_typed).drop 1 = waystoneLow rx := by
    rw [hr, waystonePoint_eq]; rfl
  have hrx_div : rx / 2 ^ 520 < 2 := div_pow520_lt_two hrx
  mvcgen [wire.encode_signature]
  all_goals try (exfalso; rename_i h_oob; simp [Array.property] at h_oob; done)
  · -- copy_from_slice 1 length
    rename_i _ _ _ _ _ _ _ _ _ _ _ hp1 _ hrs1
    rw [hp1.2.1, hrs1.2]
  · -- copy_from_slice 2 length
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 _ hss4
    rw [hp2.2.1, hss4.2]; decide
  · -- main postcondition
    rename_i sig0 hsig0 rh hrh s0 hs0 s0sh hs0sh_val hs0sh_bv hsh_lt
      p1 hp1 rs1 hrs1 rs2 sig2 hrs2 p2 hp2 ss4 hss4 ss5 hss5
    have hsig2_val : sig2.val =
        ((rh ||| 16#u8) ||| s0sh) :: (r_typed.val.drop 1 ++ (sig0.set 0#usize ((rh ||| 16#u8) ||| s0sh)).val.drop 66) := by
      have hback := hp1.2.2 rs1 (by simpa using hrs1.2)
      have htake : (sig0.set 0#usize ((rh ||| 16#u8) ||| s0sh)).val.take (1#usize).val =
          [(rh ||| 16#u8) ||| s0sh] := array_set0_take1 (by decide) sig0 _
      rw [htake, List.singleton_append, hrs1.1, show (1#usize).val = 1 by decide,
          show (66#usize).val = 66 by decide, List.cons_append] at hback
      rw [show sig2 = p1.2 rs1 by rw [← hrs2]]
      exact hback
    have hsig2_take66 : sig2.val.take 66 = ((rh ||| 16#u8) ||| s0sh) :: r_typed.val.drop 1 := by
      rw [hsig2_val]
      have hlen65 : (r_typed.val.drop 1).length = 65 := by simp [hr_len]
      rw [List.take_succ_cons, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hsig3_val : (p2.2 ss5).val = sig2.val.take 66 ++ s_raw.val.drop 1 := by
      have hback := hp2.2.2 ss4 (by rw [hss4.2]; decide)
      have hdrop131 : sig2.val.drop 131 = [] := List.drop_eq_nil_of_le (by rw [array131_len])
      rw [hss4.1, show (66#usize).val = 66 by decide, show (131#usize).val = 131 by decide,
          show (1#usize).val = 1 by decide, hdrop131, List.append_nil] at hback
      rw [hss5]; exact hback
    rw [waystoneSignature_eq, array66_waystoneLow s_raw, (array66_div_mod s_raw).1]
    unfold arrayBytes
    rw [hsig3_val, hsig2_take66, List.cons_append, List.map_cons, List.map_append,
        List.map_drop, List.map_drop]
    have hrt_d : (r_typed.val.drop 1).map (fun b => b.val) = waystoneLow rx := by
      simpa [arrayBytes, List.map_drop] using hr_drop
    rw [← List.map_drop, hrt_d]
    apply congrArg (· :: (waystoneLow rx ++ (s_raw.val.map (fun b => b.val)).drop 1))
    have hrh_eq : rh = r_typed.val[0]'(by omega) := by grind
    have hs0_eq : s0 = s_raw.val[0]'(by rw [array66_len]; omega) := by grind
    have hs0sh_eq : s0sh.bv = (s0.bv &&& 1#8) <<< 2 := by
      simpa [show (2#i32).toNat = 2 by decide] using hs0sh_bv
    change (((rh ||| 16#u8) ||| s0sh).bv).toNat = _
    simp only [UScalar.bv_or, hs0sh_eq, hrh_eq, hs0_eq]
    have hres := bv8_sig_encode (r_typed.val[0]'(by omega)).bv
      (s_raw.val[0]'(by rw [array66_len]; omega)).bv
      (by change 8 ≤ (r_typed.val[0]'(by omega)).val; omega)
      (by change (r_typed.val[0]'(by omega)).val ≤ 11; omega)
      hs0_lt
    change _ = (8 + 2 * (ry % 2) + rx / 2 ^ 520) + (16 + 4 * (s_raw.val[0]'(by rw [array66_len]; omega)).bv.toNat)
    rw [← hr0_val]; exact hres

/-- Theorem 7b: `wire::decode_signature` accepts `sig` iff `sig = WaystoneWire.signature rx ry s`
    for canonical `rx < WaystoneWire.prime` and `s < WaystoneWire.order`, recovering
    `r_typed = WaystoneWire.point rx yBit`, `x_r`, `y_r_odd`, and `s_raw`. -/
@[spec]
theorem decode_signature_spec (sig : Array Std.U8 131#usize) :
    ⦃ ⌜ True ⌝ ⦄
    wire.decode_signature sig
    ⦃ ⇓ r => ⌜
      match r with
      | .Ok dec =>
        ∃ rx yBit s, rx < waystonePrime ∧ yBit < 2 ∧ s < waystoneOrder ∧
          arrayBytes sig = waystoneSignature rx yBit s ∧
          arrayBytes dec.r_typed = waystonePoint rx yBit ∧
          bytesToNat (arrayBytes dec.x_r) = rx ∧
          (dec.y_r_odd = true ↔ yBit = 1) ∧
          bytesToNat (arrayBytes dec.s_raw) = s
      | .Err _ =>
        ¬ ∃ rx ry s, rx < waystonePrime ∧ s < waystoneOrder ∧
          arrayBytes sig = waystoneSignature rx ry s ⌝ ⦄ := by
  have hslen : sig.val.length = 131 := array131_len sig
  have hsig_split_of : ∀ h : Std.U8, h = sig.val[0]'(by omega) →
      arrayBytes sig = h.val :: (((arrayBytes sig).drop 1).take 65 ++ ((arrayBytes sig).drop 66).take 65) := by
    intro h hh
    have hlen : (arrayBytes sig).length = 131 := by simpa using arrayBytes_length sig
    have h1 : arrayBytes sig = h.val :: (arrayBytes sig).drop 1 := by
      simpa [hh] using arrayBytes_split_head (by decide) sig
    conv_lhs => rw [h1]
    congr 1
    have := List.take_append_drop 65 ((arrayBytes sig).drop 1)
    rw [List.drop_drop] at this
    have h65 : ((arrayBytes sig).drop 66).take 65 = (arrayBytes sig).drop 66 :=
      List.take_of_length_le (by simp [hlen])
    rw [h65]; exact this.symm
  mvcgen [wire.decode_signature, core.hint.black_box]
  all_goals try (exfalso; rename_i h_oob; simp [Array.property] at h_oob; done)
  · -- copy_from_slice 1 length
    rename_i _ _ _ _ _ _ hp1 _ hs1
    rw [hp1.2.1, hs1.2]
  · -- copy_from_slice 2 length
    rename_i _ _ _ _ _ _ _ _ hs1 _ _ _ hp2
    rw [hp2.2.1, hs1.2]
  · -- copy_from_slice 3 length
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp3 _ hs6
    rw [hp3.2.1, hs6.2]; decide
  · -- Ok branch
    rename_i h hh hhdr rt0 hrt0 p1 hp1 s1 hs1 s2 hs2 p2 hp2 s4 xArr hs4 b_xr hxr_true hb_xr
      shr2 hshr2_val hshr2_bv hsh2_lt p3 hp3 s6 hs6 s7 sArr hs7 b_s hs_true rArr hb_s
      shr1 hshr1_val hshr1_bv hsh1_lt
    have hh_eq : h = sig.val[0]'(by omega) := by grind
    have hsig_split := hsig_split_of h hh_eq
    have hbv := bv8_sig_decode h.bv
    have hbv_eq : (h.bv &&& ~~~7#8) = 24#8 := by
      simpa using congrArg (fun u => u.bv) hhdr
    have hdec := hbv.2 hbv_eq
    have hrArr_val : rArr.val = (h &&& 11#u8) :: (sig.val.drop 1).take 65 := by
      have hback := hp1.2.2 s1 (by simpa using hs1.2)
      have htake : (rt0.set 0#usize (h &&& 11#u8)).val.take (1#usize).val = [h &&& 11#u8] :=
        array_set0_take1 (by decide) rt0 _
      rw [htake, List.singleton_append, hs1.1, show (1#usize).val = 1 by decide,
          show (66#usize).val = 66 by decide] at hback
      rw [show rArr = p1.2 s1 by rw [← hs2]]
      exact hback
    have hxArr_val : xArr.val = (h &&& 1#u8) :: (sig.val.drop 1).take 65 := by
      have hback := hp2.2.2 s1 (by simpa using hs1.2)
      have htake : (rt0.set 0#usize (h &&& 1#u8)).val.take (1#usize).val = [h &&& 1#u8] :=
        array_set0_take1 (by decide) rt0 _
      rw [htake, List.singleton_append, hs1.1, show (1#usize).val = 1 by decide,
          show (66#usize).val = 66 by decide] at hback
      rw [show xArr = p2.2 s1 by rw [← hs4]]
      exact hback
    have hsArr_val : sArr.val = (shr2 &&& 1#u8) :: (sig.val.drop 66).take 65 := by
      have hback := hp3.2.2 s6 (by rw [hs6.2]; decide)
      have htake : (rt0.set 0#usize (shr2 &&& 1#u8)).val.take (1#usize).val = [shr2 &&& 1#u8] :=
        array_set0_take1 (by decide) rt0 _
      rw [htake, List.singleton_append, hs6.1, show (66#usize).val = 66 by decide,
          show (131#usize).val = 131 by decide] at hback
      rw [show sArr = p3.2 s6 by rw [← hs7]]
      exact hback
    set rx := bytesToNat (arrayBytes xArr)
    set yBit := ((h.bv >>> 1) &&& 1#8).toNat
    set sv := bytesToNat (arrayBytes sArr)
    have hrx_lt : rx < waystonePrime := hb_xr.1 hxr_true
    have hsv_lt : sv < waystoneOrder := hb_s.1 hs_true
    have hrx_div : rx / 2 ^ 520 = (h &&& 1#u8).val := by
      rw [(array66_div_mod xArr).1]; simp [hxArr_val]
    have hshr2_eq : shr2.bv = h.bv >>> 2 := by
      simpa [show (2#i32).toNat = 2 by decide] using hshr2_bv
    have hshr1_eq : shr1.bv = h.bv >>> 1 := by
      simpa [show (1#i32).toNat = 1 by decide] using hshr1_bv
    have hsv_div : sv / 2 ^ 520 = ((h.bv >>> 2) &&& 1#8).toNat := by
      rw [(array66_div_mod sArr).1]
      simp only [hsArr_val, List.getElem_cons_zero]
      change ((shr2 &&& 1#u8).bv).toNat = _
      simp only [UScalar.bv_and, hshr2_eq]; rfl
    have hrx_low : waystoneLow rx = ((arrayBytes sig).drop 1).take 65 := by
      rw [array66_waystoneLow xArr]
      simp [arrayBytes, hxArr_val, List.map_take]
    have hsv_low : waystoneLow sv = ((arrayBytes sig).drop 66).take 65 := by
      rw [array66_waystoneLow sArr]
      simp [arrayBytes, hsArr_val, List.map_take, List.map_drop]
    refine ⟨rx, yBit, sv, hrx_lt, hdec.2.1, hsv_lt, ?_, ?_, rfl, ?_, rfl⟩
    · rw [waystoneSignature_eq, hsig_split, hrx_low, hsv_low, hrx_div, hsv_div,
          Nat.mod_eq_of_lt hdec.2.1]
      apply congrArg (· :: (((arrayBytes sig).drop 1).take 65 ++ ((arrayBytes sig).drop 66).take 65))
      exact hdec.2.2.2.2
    · rw [waystonePoint_eq, hrx_div, hrx_low, Nat.mod_eq_of_lt hdec.2.1]
      simp only [arrayBytes, hrArr_val, List.map_cons, List.map_take, List.map_drop]
      apply congrArg (· :: (((sig.val.map (fun b => b.val)).drop 1).take 65))
      exact hdec.2.2.2.1
    · simp only [decide_eq_true_eq]
      constructor
      · intro heq
        have := congrArg (fun u => u.bv.toNat) heq
        simpa [yBit, hshr1_eq] using this
      · intro hy1
        apply UScalar.eq_of_val_eq
        change ((shr1 &&& 1#u8).bv).toNat = 1
        simpa [yBit, hshr1_eq] using hy1
  · -- s >= n branch
    rename_i h hh hhdr rt0 hrt0 p1 hp1 s1 hs1 s2 hs2 p2 hp2 s4 xArr hs4 b_xr hxr_true hb_xr
      shr2 hshr2_val hshr2_bv hsh2_lt p3 hp3 s6 hs6 s7 sArr hs7 b_s hs_false hb_s
    rintro ⟨rx, ry, sv, hrx_lt, hsv_lt, heq⟩
    have hh_eq : h = sig.val[0]'(by omega) := by grind
    have hsig_split := hsig_split_of h hh_eq
    have hbv := bv8_sig_decode h.bv
    have hbv_eq : (h.bv &&& ~~~7#8) = 24#8 := by
      simpa using congrArg (fun u => u.bv) hhdr
    have hdec := hbv.2 hbv_eq
    have hshr2_eq : shr2.bv = h.bv >>> 2 := by
      simpa [show (2#i32).toNat = 2 by decide] using hshr2_bv
    have hsArr_val : sArr.val = (shr2 &&& 1#u8) :: (sig.val.drop 66).take 65 := by
      have hback := hp3.2.2 s6 (by rw [hs6.2]; decide)
      have htake : (rt0.set 0#usize (shr2 &&& 1#u8)).val.take (1#usize).val = [shr2 &&& 1#u8] :=
        array_set0_take1 (by decide) rt0 _
      rw [htake, List.singleton_append, hs6.1, show (66#usize).val = 66 by decide,
          show (131#usize).val = 131 by decide] at hback
      rw [show sArr = p3.2 s6 by rw [← hs7]]
      exact hback
    rw [waystoneSignature_eq, hsig_split] at heq
    injection heq with hhd htl
    have hrx_div : rx / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hrx_lt waystonePrime_lt_pow521)
    have hsv_div : sv / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hsv_lt waystoneOrder_lt_pow521)
    have hs_bit : ((h.bv >>> 2) &&& 1#8).toNat = sv / 2 ^ 520 := by
      have h0 : h.val = h.bv.toNat := rfl
      have := hdec.2.2.2.2
      have := hdec.1; have := hdec.2.1; have := hdec.2.2.1
      omega
    have htl_s : ((arrayBytes sig).drop 66).take 65 = waystoneLow sv := by
      have hlen_l : (((arrayBytes sig).drop 1).take 65).length = 65 := by simp [arrayBytes_length]
      have hlen_r : (waystoneLow rx).length = 65 := waystoneLow_length rx
      have := congrArg (List.drop 65) htl
      rwa [List.drop_left' hlen_l, List.drop_left' hlen_r] at this
    have hsArr_eq : bytesToNat (arrayBytes sArr) = sv := by
      rw [array66_decomp sArr]
      have hs0_v : (sArr.val[0]'(by rw [array66_len]; omega)).val = sv / 2 ^ 520 := by
        simp only [hsArr_val, List.getElem_cons_zero]
        change ((shr2 &&& 1#u8).bv).toNat = sv / 2 ^ 520
        simp only [UScalar.bv_and, hshr2_eq]
        exact hs_bit
      have hsd : (arrayBytes sArr).drop 1 = waystoneLow sv := by
        simpa [arrayBytes, hsArr_val, List.map_take, List.map_drop] using htl_s
      rw [hs0_v, hsd, bytesToNat_waystoneLow, Nat.mul_comm, Nat.div_add_mod]
    exact hs_false (hb_s.2 (hsArr_eq ▸ hsv_lt))
  · -- x_r >= p branch
    rename_i h hh hhdr rt0 hrt0 p1 hp1 s1 hs1 s2 hs2 p2 hp2 s4 xArr hs4 b_xr hxr_false hb_xr
    rintro ⟨rx, ry, sv, hrx_lt, hsv_lt, heq⟩
    have hh_eq : h = sig.val[0]'(by omega) := by grind
    have hsig_split := hsig_split_of h hh_eq
    have hbv := bv8_sig_decode h.bv
    have hbv_eq : (h.bv &&& ~~~7#8) = 24#8 := by
      simpa using congrArg (fun u => u.bv) hhdr
    have hdec := hbv.2 hbv_eq
    have hxArr_val : xArr.val = (h &&& 1#u8) :: (sig.val.drop 1).take 65 := by
      have hback := hp2.2.2 s1 (by simpa using hs1.2)
      have htake : (rt0.set 0#usize (h &&& 1#u8)).val.take (1#usize).val = [h &&& 1#u8] :=
        array_set0_take1 (by decide) rt0 _
      rw [htake, List.singleton_append, hs1.1, show (1#usize).val = 1 by decide,
          show (66#usize).val = 66 by decide] at hback
      rw [show xArr = p2.2 s1 by rw [← hs4]]
      exact hback
    rw [waystoneSignature_eq, hsig_split] at heq
    injection heq with hhd htl
    have hrx_div : rx / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hrx_lt waystonePrime_lt_pow521)
    have hsv_div : sv / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hsv_lt waystoneOrder_lt_pow521)
    have hx_bit : (h.bv &&& 1#8).toNat = rx / 2 ^ 520 := by
      have h0 : h.val = h.bv.toNat := rfl
      have := hdec.2.2.2.2
      have := hdec.1; have := hdec.2.1; have := hdec.2.2.1
      omega
    have htl_x : ((arrayBytes sig).drop 1).take 65 = waystoneLow rx := by
      have hlen_l : (((arrayBytes sig).drop 1).take 65).length = 65 := by simp [arrayBytes_length]
      have hlen_r : (waystoneLow rx).length = 65 := waystoneLow_length rx
      have := congrArg (List.take 65) htl
      rwa [List.take_left' hlen_l, List.take_left' hlen_r] at this
    have hxArr_eq : bytesToNat (arrayBytes xArr) = rx := by
      rw [array66_decomp xArr]
      have hx0_v : (xArr.val[0]'(by rw [array66_len]; omega)).val = rx / 2 ^ 520 := by
        simp only [hxArr_val, List.getElem_cons_zero]
        exact hx_bit
      have hxd : (arrayBytes xArr).drop 1 = waystoneLow rx := by
        simpa [arrayBytes, hxArr_val, List.map_take, List.map_drop] using htl_x
      rw [hx0_v, hxd, bytesToNat_waystoneLow, Nat.mul_comm, Nat.div_add_mod]
    exact hxr_false (hb_xr.2 (hxArr_eq ▸ hrx_lt))
  · -- bad header branch
    rename_i h hh hnhdr
    rintro ⟨rx, ry, sv, hrx_lt, hsv_lt, heq⟩
    have hh_eq : h = sig.val[0]'(by omega) := by grind
    have hsig_split := hsig_split_of h hh_eq
    rw [waystoneSignature_eq, hsig_split] at heq
    injection heq with hhd _
    have hrx_div : rx / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hrx_lt waystonePrime_lt_pow521)
    have hsv_div : sv / 2 ^ 520 < 2 := div_pow520_lt_two (Nat.lt_trans hsv_lt waystoneOrder_lt_pow521)
    have hbv := bv8_sig_decode h.bv
    have h0 : h.val = h.bv.toNat := rfl
    have hbv_eq : (h.bv &&& ~~~7#8) = 24#8 := hbv.1.2 ⟨by omega, by omega⟩
    apply hnhdr
    exact UScalar.eq_of_val_eq (by
      change ((h &&& ~~~7#u8).bv).toNat = (24#u8).bv.toNat
      simpa using congrArg BitVec.toNat hbv_eq)

end Secp521r1LeanCheck.Verification
