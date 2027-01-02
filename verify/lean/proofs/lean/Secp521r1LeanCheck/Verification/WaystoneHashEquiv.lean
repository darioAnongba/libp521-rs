import Secp521r1LeanCheck.Verification.WaystoneEquiv

set_option exponentiation.threshold 600
set_option linter.deprecated.syntax false

namespace Secp521r1LeanCheck.Verification

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open Std.Do WP RustM
open secp521r1_lean_check

/-!
# SHA-256 and `bip-schnorr-secp521r1` challenge equivalence

Proves that the extracted Rust `sha256` implementation (`compress_block`,
`Sha256::new`, `Sha256::from_midstate`, `Sha256::update_const`, `Sha256::update`,
`Sha256::finalize`, `tagged_midstate`, `MIDSTATE_CHALLENGE`, and `challenge`)
is exact-equivalent to the concrete `WaystoneHash` instantiation exported in
`P521.Waystone.Refinement.concrete` (from `Roasbeef/libp521`).
-/

/-! ## Part 1: Concrete `WaystoneHash` instantiation (matching `WaystoneConcrete.lean`) -/

def bitsAux (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => 0
  | k + 1 => fun x y =>
    if x = 0 then if f false true then y else 0
    else if y = 0 then if f true false then x else 0
    else
      let r := bitsAux f k (x / 2) (y / 2)
      if f (x % 2 = 1) (y % 2 = 1) then r + r + 1 else r + r

def bits (f : Bool → Bool → Bool) (x y : Nat) : Nat :=
  bitsAux f (x + 1) x y

theorem bits_eq (f : Bool → Bool → Bool) : bits f = Nat.bitwise f := by
  have aux (k x y : Nat) (h : x < k) : bitsAux f k x y = Nat.bitwise f x y := by
    induction k generalizing x y with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      rw [bitsAux, Nat.bitwise.eq_def]
      by_cases hx : x = 0
      · simp only [hx, ite_true]
      · simp only [hx, ite_false]
        by_cases hy : y = 0
        · simp only [hy, ite_true]
        · simp only [hy, ite_false]
          have hdiv : x / 2 < k := by omega
          rw [ih (x / 2) (y / 2) hdiv]
  funext x y
  exact aux (x + 1) x y (Nat.lt_succ_self _)

lemma bits_bne_eq (x y : Nat) : bits bne x y = x ^^^ y := by
  rw [bits_eq]; rfl

lemma bits_and_eq (x y : Nat) : bits and x y = x &&& y := by
  rw [bits_eq]; rfl

lemma bits_or_eq (x y : Nat) : bits or x y = x ||| y := by
  rw [bits_eq]; rfl

@[irreducible]
def listLoop (lo hi : Nat) (step : List Nat → Nat → List Nat) (init : List Nat) : List Nat :=
  (List.range' lo (hi - lo)).foldl step init

def listGet (a : List Nat) (i : Nat) : Nat :=
  (a.drop i).head?.getD 0

lemma listGet_eq_getElem (a : List Nat) (i : Nat) (hi : i < a.length) :
    listGet a i = a[i] := by
  unfold listGet
  rw [List.head?_drop, List.getElem?_eq_getElem hi]
  rfl

lemma listLoop_self (lo : Nat) (step : List Nat → Nat → List Nat) (init : List Nat) :
    listLoop lo lo step init = init := by
  unfold listLoop; simp

lemma listLoop_succ (lo hi : Nat) (h : lo ≤ hi)
    (step : List Nat → Nat → List Nat) (init : List Nat) :
    listLoop lo (hi + 1) step init = step (listLoop lo hi step init) hi := by
  unfold listLoop
  have hsub : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [hsub, List.range'_concat, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have hadd : lo + 1 * (hi - lo) = hi := by omega
  rw [hadd]

def u32List {N : Std.Usize} (a : Array Std.U32 N) : List Nat :=
  a.val.map (fun w => w.val)

def sliceBytes (s : Slice Std.U8) : List Nat :=
  s.val.map (fun b => b.val)

lemma u32List_length {N : Std.Usize} (a : Array Std.U32 N) :
    (u32List a).length = N.val := by
  simp [u32List, a.property]

lemma u32List_getElem {N : Std.Usize} (a : Array Std.U32 N) (i : Nat) (hi : i < N.val) :
    (u32List a)[i]'(by rw [u32List_length]; exact hi) =
      (a.val[i]'(by rw [a.property]; exact hi)).val := by
  simp [u32List]

lemma sliceBytes_length (s : Slice Std.U8) :
    (sliceBytes s).length = s.val.length := by
  simp [sliceBytes]

lemma sliceBytes_getElem (s : Slice Std.U8) (i : Nat) (hi : i < s.val.length) :
    (sliceBytes s)[i]'(by rw [sliceBytes_length]; exact hi) = (s.val[i]'hi).val := by
  simp [sliceBytes]

/-- Concrete `WaystoneHash` operations matching `P521.Waystone.Refinement.concrete`. -/
def whInitial : List Nat :=
  WaystoneHash.initial id (· % Nat.pow 2 32) [] (fun a x => a ++ [x])

def whConstants : List Nat :=
  WaystoneHash.constants id (· % Nat.pow 2 32) [] (fun a x => a ++ [x])

def whRot (x n : Nat) : Nat :=
  WaystoneHash.rot id Nat.sub (bits or) (· >>> ·) (fun x n => (x <<< n) % Nat.pow 2 32) x n

def whExtend (w : List Nat) (i : Nat) : List Nat :=
  WaystoneHash.extend id Nat.sub (fun x y => (x + y) % Nat.pow 2 32)
    (bits bne) (bits or) (· >>> ·) (fun x n => (x <<< n) % Nat.pow 2 32)
    (fun a x => a ++ [x]) listGet w i

def whSeed (block : List Nat) : List Nat :=
  (List.range 16).map fun i =>
    let off := 4 * i
    bytesToNat ((block.drop off).take 4) % Nat.pow 2 32

def whSchedule (block : List Nat) : List Nat :=
  WaystoneHash.schedule id Nat.add Nat.sub Nat.mul (· % Nat.pow 2 32)
    (fun x y => (x + y) % Nat.pow 2 32) (bits bne) (bits or)
    (· >>> ·) (fun x n => (x <<< n) % Nat.pow 2 32)
    (fun b i j => (b.drop i).take (j - i)) bytesToNat
    (fun a x => a ++ [x]) listGet (fun n f => (List.range n).map f) listLoop block

def whRound (k w v : List Nat) (i : Nat) : List Nat :=
  WaystoneHash.round id Nat.sub (fun x y => (x + y) % Nat.pow 2 32)
    (bits bne) (bits and) (bits or) (fun x => Nat.pow 2 32 - 1 - x)
    (· >>> ·) (fun x n => (x <<< n) % Nat.pow 2 32)
    [] (fun a x => a ++ [x]) listGet k w v i

@[irreducible]
def whCompress (state : List Nat) (block : List Nat) : List Nat :=
  WaystoneHash.compress id Nat.add Nat.sub Nat.mul (· % Nat.pow 2 32)
    (fun x y => (x + y) % Nat.pow 2 32) (bits bne) (bits and) (bits or)
    (fun x => Nat.pow 2 32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % Nat.pow 2 32)
    (fun b i j => (b.drop i).take (j - i)) bytesToNat
    [] (fun a x => a ++ [x]) listGet (fun n f => (List.range n).map f)
    List.zipWith listLoop state block

noncomputable def whPad (input : List Nat) : List Nat :=
  WaystoneHash.pad id Nat.sub Nat.mul Nat.mod List.length List.append List.replicate
    waystoneBigEndian input

def whBlocks (padded : List Nat) : List Nat :=
  WaystoneHash.blocks id Nat.add Nat.sub Nat.mul Nat.div (· % Nat.pow 2 32)
    (fun x y => (x + y) % Nat.pow 2 32) (bits bne) (bits and) (bits or)
    (fun x => Nat.pow 2 32 - 1 - x) (· >>> ·) (fun x n => (x <<< n) % Nat.pow 2 32)
    List.length (fun b i j => (b.drop i).take (j - i)) bytesToNat
    [] (fun a x => a ++ [x]) listGet (fun n f => (List.range n).map f)
    List.zipWith listLoop padded

noncomputable def whDigest (input : List Nat) : List Nat :=
  WaystoneHash.digest id Nat.add Nat.sub Nat.mul Nat.div Nat.mod
    (· % Nat.pow 2 32) id (fun x y => (x + y) % Nat.pow 2 32)
    (bits bne) (bits and) (bits or) (fun x => Nat.pow 2 32 - 1 - x)
    (· >>> ·) (fun x n => (x <<< n) % Nat.pow 2 32)
    List.length [] List.append List.replicate (fun b i j => (b.drop i).take (j - i))
    bytesToNat waystoneBigEndian [] (fun a x => a ++ [x]) listGet
    (fun n f => (List.range n).map f) List.zipWith List.foldl listLoop input

lemma whInitial_eq : u32List sha256.SHA256_IV = whInitial := by
  unfold u32List sha256.SHA256_IV whInitial WaystoneHash.initial
  decide

lemma whConstants_eq : u32List sha256.SHA256_K = whConstants := by
  unfold u32List sha256.SHA256_K whConstants WaystoneHash.constants
  decide

lemma whConstants_length : whConstants.length = 64 := by
  rw [← whConstants_eq, u32List_length]; decide

lemma whSchedule_eq (block : List Nat) :
    whSchedule block = listLoop 16 64 whExtend (whSeed block) := by
  unfold whSchedule WaystoneHash.schedule whExtend whSeed
  apply congrArg (listLoop 16 64 _)
  apply List.map_congr_left
  intro i _
  have hsub : Nat.add (Nat.mul 4 i) 4 - Nat.mul 4 i = 4 := by
    change (4 * i + 4) - (4 * i) = 4; omega
  change bytesToNat ((block.drop (Nat.mul 4 i)).take (Nat.add (Nat.mul 4 i) 4 - Nat.mul 4 i)) % Nat.pow 2 32 = _
  rw [hsub]; rfl

lemma whExtend_length (w : List Nat) (i : Nat) :
    (whExtend w i).length = w.length + 1 := by
  simp [whExtend, WaystoneHash.extend]

lemma whSchedule_loop_length (seed : List Nat) (hi : Nat) (h16 : 16 ≤ hi) :
    (listLoop 16 hi whExtend seed).length = seed.length + (hi - 16) := by
  induction hi with
  | zero => omega
  | succ k ih =>
    by_cases hk : 16 ≤ k
    · rw [listLoop_succ 16 k hk, whExtend_length, ih hk]; omega
    · have hk16 : k + 1 = 16 := by omega
      rw [hk16, listLoop_self]; simp

lemma whSchedule_length (block : List Nat) : (whSchedule block).length = 64 := by
  rw [whSchedule_eq, whSchedule_loop_length _ 64 (by decide)]
  simp [whSeed]

lemma whCompress_eq (state block : List Nat) :
    whCompress state block =
      List.zipWith (fun x y => (x + y) % Nat.pow 2 32) state
        (listLoop 0 64 (whRound whConstants (whSchedule block)) state) := by
  unfold whCompress; rfl

/-! ## Part 2: BitVec / CoreModels `@[spec]` bridge lemmas -/

lemma bv32_rot_xor_eq_or (x : BitVec 32) (n : Nat) (hn0 : 0 < n) (hn32 : n < 32) :
    (x >>> n) ^^^ (x <<< (32 - n)) = (x >>> n) ||| (x <<< (32 - n)) := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    BitVec.getElem_shiftLeft]
  by_cases h : i < 32 - n
  · have h1 : ¬ (32 - n ≤ i) := by omega
    have h2 : ¬ (decide (i < 32 - n) = false) := by simp [h]
    simp_all
  · have h2 : ¬ (n + i < 32) := by omega
    simp_all

lemma bv32_maj_comm (a b c : BitVec 32) :
    ((a &&& b) ^^^ (a &&& c)) ^^^ (b &&& c) = ((a &&& b) ^^^ (b &&& c)) ^^^ (c &&& a) := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

lemma u32_xor_val (x y : Std.U32) : (x ^^^ y).val = x.val ^^^ y.val := by
  change (x.bv ^^^ y.bv).toNat = x.bv.toNat ^^^ y.bv.toNat
  exact BitVec.toNat_xor x.bv y.bv

lemma u32_and_val (x y : Std.U32) : (x &&& y).val = x.val &&& y.val := by
  change (x.bv &&& y.bv).toNat = x.bv.toNat &&& y.bv.toNat
  exact BitVec.toNat_and x.bv y.bv

lemma u32_or_val (x y : Std.U32) : (x ||| y).val = x.val ||| y.val := by
  change (x.bv ||| y.bv).toNat = x.bv.toNat ||| y.bv.toNat
  exact BitVec.toNat_or x.bv y.bv

lemma u32_not_val (x : Std.U32) : (~~~ x).val = Nat.pow 2 32 - 1 - x.val := by
  change (~~~ x.bv).toNat = Nat.pow 2 32 - 1 - x.bv.toNat
  rw [BitVec.toNat_not]

lemma u32_wrapping_add_val (x y : Std.U32) :
    (Aeneas.Std.U32.wrapping_add x y).val = (x.val + y.val) % Nat.pow 2 32 := by
  change (x.bv + y.bv).toNat = (x.bv.toNat + y.bv.toNat) % Nat.pow 2 32
  exact BitVec.toNat_add x.bv y.bv

lemma u64_wrapping_add_val (x y : Std.U64) :
    (Aeneas.Std.U64.wrapping_add x y).val = (x.val + y.val) % Nat.pow 2 64 := by
  change (x.bv + y.bv).toNat = (x.bv.toNat + y.bv.toNat) % Nat.pow 2 64
  exact BitVec.toNat_add x.bv y.bv

lemma u64_wrapping_mul_val (x y : Std.U64) :
    (Aeneas.Std.U64.wrapping_mul x y).val = (x.val * y.val) % Nat.pow 2 64 := by
  change (x.bv * y.bv).toNat = (x.bv.toNat * y.bv.toNat) % Nat.pow 2 64
  exact BitVec.toNat_mul x.bv y.bv

@[spec]
theorem u32_wrapping_add_spec (x y : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄
    core.num.U32.wrapping_add x y
    ⦃ ⇓ r => ⌜ r.val = (x.val + y.val) % Nat.pow 2 32 ⌝ ⦄ := by
  mvcgen [core.num.U32.wrapping_add, rust_primitives.arithmetic.wrapping_add_u32]

@[spec]
theorem u64_wrapping_add_spec (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    core.num.U64.wrapping_add x y
    ⦃ ⇓ r => ⌜ r.val = (x.val + y.val) % Nat.pow 2 64 ⌝ ⦄ := by
  mvcgen [core.num.U64.wrapping_add, rust_primitives.arithmetic.wrapping_add_u64]

@[spec]
theorem u64_wrapping_mul_spec (x y : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    core.num.U64.wrapping_mul x y
    ⦃ ⇓ r => ⌜ r.val = (x.val * y.val) % Nat.pow 2 64 ⌝ ⦄ := by
  mvcgen [core.num.U64.wrapping_mul, rust_primitives.arithmetic.wrapping_mul_u64]

@[spec]
theorem u32_rotate_right_spec (x n : Std.U32) (hn0 : 0 < n.val) (hn32 : n.val < 32) :
    ⦃ ⌜ True ⌝ ⦄
    core.num.U32.rotate_right x n
    ⦃ ⇓ r => ⌜ r.val = whRot x.val n.val ⌝ ⦄ := by
  mvcgen [core.num.U32.rotate_right]
  · -- m = 0 unreachable
    rename_i m hm hm0
    have : m.val = n.val := by rw [hm]; exact Nat.mod_eq_of_lt hn32
    have hm0' : m.val = 0 := by simp [hm0]
    omega
  · -- main branch
    rename_i m hm hmne i1 hi1_val hi1_bv _ i2 hi2 _ i3 hi3_val hi3_bv _
    have hm_val : m.val = n.val := by rw [hm]; exact Nat.mod_eq_of_lt hn32
    have hi2_val : i2.val = 32 - n.val := by
      have : i2.val = 32 - m.val := by simpa using hi2
      omega
    have hbv : (i1 ^^^ i3).bv = (x.bv >>> n.val) ^^^ (x.bv <<< (32 - n.val)) := by
      rw [UScalar.bv_xor, hi1_bv, hi3_bv, hm_val, hi2_val]
    have hor : (x.bv >>> n.val) ^^^ (x.bv <<< (32 - n.val)) =
        (x.bv >>> n.val) ||| (x.bv <<< (32 - n.val)) :=
      bv32_rot_xor_eq_or x.bv n.val hn0 hn32
    change (i1 ^^^ i3).bv.toNat = whRot x.val n.val
    rw [hbv, hor, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    unfold whRot WaystoneHash.rot
    rw [bits_or_eq]
    rfl
  all_goals scalar_tac

lemma nat_or_shift8 (b q : Nat) (hb : b < 256) : b ||| (q <<< 8) = 256 * q + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · have h1 : ¬ (8 ≤ i) := by omega
    simp only [h1, decide_false, Bool.false_and, Bool.or_false]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    have h256 : 256 = 2 ^ i * (2 * 2 ^ (7 - i)) := by
      have : 2 ^ i * (2 * 2 ^ (7 - i)) = 2 ^ (i + (1 + (7 - i))) := by
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
      rw [this]
      have : i + (1 + (7 - i)) = 8 := by omega
      rw [this]; rfl
    have hdiv : (256 * q + b) / 2 ^ i = 2 * (2 ^ (7 - i) * q) + b / 2 ^ i := by
      conv_lhs => rw [h256, Nat.mul_assoc]
      rw [Nat.mul_add_div (Nat.two_pow_pos i), Nat.mul_assoc]
    rw [hdiv]
    congr 1; rw [Nat.mul_add_mod]
  · have h1 : 8 ≤ i := by omega
    have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
      have : 2 ^ i = 2 ^ (8 + (i - 8)) := by congr 1; omega
      rw [this, Nat.pow_add]
    have hb_lt : b < 2 ^ i := by
      have : 256 ≤ 2 ^ i := by rw [hpow]; exact Nat.le_mul_of_pos_right 256 (Nat.two_pow_pos _)
      omega
    have hbt : b.testBit i = false := Nat.testBit_lt_two_pow hb_lt
    simp only [hbt, h1, decide_true, Bool.true_and, Bool.false_or]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv : (256 * q + b) / 256 = q := by omega
    rw [hdiv]

lemma bv_fromLEBytes_toNat (l : List (BitVec 8)) :
    (BitVec.fromLEBytes l).toNat =
      l.foldr (fun b acc => b.toNat + 256 * acc) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    unfold BitVec.fromLEBytes
    simp only [List.length_cons, List.foldr_cons]
    have hlt_b : b.toNat < 2 ^ 8 := b.isLt
    have hlt_l : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := (BitVec.fromLEBytes l).isLt
    have hle : 8 * l.length ≤ 8 * (l.length + 1) := by omega
    have hlt_mod : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * (l.length + 1)) :=
      lt_of_lt_of_le hlt_l (Nat.pow_le_pow_right (by omega) hle)
    have hlt_b_w : b.toNat < 2 ^ (8 * (l.length + 1)) :=
      lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) (by omega : 8 ≤ 8 * (l.length + 1)))
    have hshift : ((BitVec.fromLEBytes l).setWidth (8 * (l.length + 1)) <<< 8).toNat =
        (BitVec.fromLEBytes l).toNat <<< 8 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt_mod,
          Nat.shiftLeft_eq]
      have hpow : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 2 ^ 8 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have hprod : (BitVec.fromLEBytes l).toNat * 2 ^ 8 < 2 ^ (8 * (l.length + 1)) := by
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hlt_l (by omega)
      rw [Nat.mod_eq_of_lt hprod]
    rw [BitVec.toNat_or, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt_b_w, hshift,
        nat_or_shift8 _ _ hlt_b, ih]
    omega

lemma bv_fromBEBytes4_toNat (b0 b1 b2 b3 : BitVec 8) :
    (BitVec.fromBEBytes [b0, b1, b2, b3]).toNat =
      bytesToNat [b0.toNat, b1.toNat, b2.toNat, b3.toNat] := by
  unfold BitVec.fromBEBytes
  rw [BitVec.toNat_cast]
  change (BitVec.fromLEBytes [b3, b2, b1, b0]).toNat = _
  rw [bv_fromLEBytes_toNat]
  simp [bytesToNat, WaystoneWire.readInt]
  omega

@[spec]
theorem u32_from_be_bytes_spec (a : Array Std.U8 4#usize) :
    ⦃ ⌜ True ⌝ ⦄
    core.num.U32.from_be_bytes a
    ⦃ ⇓ r => ⌜ r.val = bytesToNat (arrayBytes a) % Nat.pow 2 32 ⌝ ⦄ := by
  mvcgen [core.num.U32.from_be_bytes, rust_primitives.arithmetic.from_be_bytes_u32]
  have hlen4 : a.val.length = 4 := by simp [a.property]
  simp only [Aeneas.Std.core.num.U32.from_be_bytes, UScalar.val, BitVec.toNat_cast]
  have hal : ∃ b0 b1 b2 b3 : Std.U8, a.val = [b0, b1, b2, b3] := by
    match h : a.val, hlen4 with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
  rcases hal with ⟨b0, b1, b2, b3, ha⟩
  unfold arrayBytes
  rw [ha]
  change (BitVec.fromBEBytes [b0.bv, b1.bv, b2.bv, b3.bv]).toNat =
    bytesToNat [b0.bv.toNat, b1.bv.toNat, b2.bv.toNat, b3.bv.toNat] % Nat.pow 2 32
  rw [bv_fromBEBytes4_toNat]
  have hlt : bytesToNat [b0.bv.toNat, b1.bv.toNat, b2.bv.toNat, b3.bv.toNat] < 2 ^ 32 := by
    have := bytesToNat_lt_pow [b0.bv.toNat, b1.bv.toNat, b2.bv.toNat, b3.bv.toNat]
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> exact BitVec.isLt _)
    simpa using this
  exact (Nat.mod_eq_of_lt hlt).symm

lemma bv_setWidth_setWidth8 {w k : Nat} (x : BitVec w) (h8 : 8 ≤ k) :
    (x.setWidth k).setWidth 8 = x.setWidth 8 := by
  ext i hi
  simp only [BitVec.getElem_setWidth]
  have hik : i < k := by omega
  simp [hik]

lemma bv_toLEBytes_step {w k : Nat} (x : BitVec w) (s : Nat) (hk : s + k = w) (h8 : 8 ≤ k) :
    (((x >>> s).setWidth k) >>> 8).setWidth (k - 8) = (x >>> (s + 8)).setWidth (k - 8) := by
  ext i hi
  simp only [BitVec.getElem_setWidth]
  have h1 : 8 + i < k := by omega
  have h2 : s + (8 + i) < w := by omega
  simp [h1, h2, Nat.add_assoc]

lemma bv32_toBEBytes_map (x : BitVec 32) :
    x.toBEBytes.map (fun b => b.toNat) = waystoneBigEndian 4 x.toNat := by
  have hle : x.toLEBytes =
      [x.setWidth 8, (x >>> 8).setWidth 8, (x >>> 16).setWidth 8, (x >>> 24).setWidth 8] := by
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), bv_toLEBytes_step x 8 (by omega) (by omega)]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), bv_toLEBytes_step x 16 (by omega) (by omega)]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), BitVec.toLEBytes]
    simp
  have hbe : x.toBEBytes =
      [(x >>> 24).setWidth 8, (x >>> 16).setWidth 8, (x >>> 8).setWidth 8, x.setWidth 8] := by
    rw [BitVec.toBEBytes, hle]; rfl
  rw [hbe]
  simp only [List.map_cons, List.map_nil, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [waystoneBigEndian_succ, waystoneBigEndian_succ, waystoneBigEndian_succ,
      waystoneBigEndian_succ, waystoneBigEndian_zero]
  simp only [List.nil_append, List.cons_append]
  have hx := x.isLt
  refine congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) rfl

@[spec]
theorem u32_to_be_bytes_spec (x : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄
    core.num.U32.to_be_bytes x
    ⦃ ⇓ a => ⌜ arrayBytes a = waystoneBigEndian 4 x.val ⌝ ⦄ := by
  mvcgen [core.num.U32.to_be_bytes, rust_primitives.arithmetic.to_be_bytes_u32]
  unfold arrayBytes Aeneas.Std.core.num.U32.to_be_bytes
  simp only [Array.from_val, List.map_map]
  exact bv32_toBEBytes_map x.bv

lemma bv64_toBEBytes_map (x : BitVec 64) :
    x.toBEBytes.map (fun b => b.toNat) = waystoneBigEndian 8 x.toNat := by
  have hle : x.toLEBytes =
      [x.setWidth 8, (x >>> 8).setWidth 8, (x >>> 16).setWidth 8, (x >>> 24).setWidth 8,
       (x >>> 32).setWidth 8, (x >>> 40).setWidth 8, (x >>> 48).setWidth 8, (x >>> 56).setWidth 8] := by
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), bv_toLEBytes_step x 8 (by omega) (by omega)]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), bv_toLEBytes_step x 16 (by omega) (by omega)]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), bv_toLEBytes_step x 24 (by omega) (by omega)]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), bv_toLEBytes_step x 32 (by omega) (by omega)]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), bv_toLEBytes_step x 40 (by omega) (by omega)]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), bv_toLEBytes_step x 48 (by omega) (by omega)]
    rw [BitVec.toLEBytes]
    simp only [gt_iff_lt, Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
    rw [bv_setWidth_setWidth8 _ (by omega), BitVec.toLEBytes]
    simp
  have hbe : x.toBEBytes =
      [(x >>> 56).setWidth 8, (x >>> 48).setWidth 8, (x >>> 40).setWidth 8, (x >>> 32).setWidth 8,
       (x >>> 24).setWidth 8, (x >>> 16).setWidth 8, (x >>> 8).setWidth 8, x.setWidth 8] := by
    rw [BitVec.toBEBytes, hle]; rfl
  rw [hbe]
  simp only [List.map_cons, List.map_nil, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [waystoneBigEndian_succ, waystoneBigEndian_succ, waystoneBigEndian_succ,
      waystoneBigEndian_succ, waystoneBigEndian_succ, waystoneBigEndian_succ,
      waystoneBigEndian_succ, waystoneBigEndian_succ, waystoneBigEndian_zero]
  simp only [List.nil_append, List.cons_append]
  have hx := x.isLt
  refine congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) <|
    congrArg₂ List.cons (by omega) rfl

@[spec]
theorem u64_to_be_bytes_spec (x : Std.U64) :
    ⦃ ⌜ True ⌝ ⦄
    core.num.U64.to_be_bytes x
    ⦃ ⇓ a => ⌜ arrayBytes a = waystoneBigEndian 8 x.val ⌝ ⦄ := by
  mvcgen [core.num.U64.to_be_bytes, rust_primitives.arithmetic.to_be_bytes_u64]
  unfold arrayBytes Aeneas.Std.core.num.U64.to_be_bytes
  simp only [Array.from_val, List.map_map]
  exact bv64_toBEBytes_map x.bv

@[spec]
theorem slice_index_range_spec {T : Type} (s : Slice T) (lo hi : Std.Usize)
    (hlo : lo.val ≤ hi.val) (hhi : hi.val ≤ s.val.length) :
    ⦃ ⌜ True ⌝ ⦄
    core.Slice.Insts.CoreOpsIndexIndex.index
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice T)
      s { start := lo, «end» := hi }
    ⦃ ⇓ r => ⌜ r.val = (s.val.drop lo.val).take (hi.val - lo.val) ∧
               r.val.length = hi.val - lo.val ⌝ ⦄ := by
  mvcgen [core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length, rust_primitives.slice.slice_slice,
    -Slice.subslice_spec.mvcgen_spec, Slice.subslice]
  all_goals simp_all [List.slice]
  omega

/-! ## Part 3: `sha256::compress_block` equivalence to `WaystoneHash.compress` -/

lemma array_set_u32List_take {N : Std.Usize} (w : Array Std.U32 N) (i : Std.Usize) (v : Std.U32)
    (hi : i.val < N.val) :
    (u32List (w.set i v)).take (i.val + 1) = (u32List w).take i.val ++ [v.val] := by
  have hlen : (u32List (w.set i v)).length = N.val := u32List_length _
  have hlen' : (u32List w).length = N.val := u32List_length _
  have htake_len : ((u32List w).take i.val).length = i.val := by simp [hlen']; omega
  apply List.ext_getElem
  · simp [hlen, hlen']; omega
  · intro k hk1 hk2
    have hk_lt : k < i.val + 1 := by simp [hlen] at hk1; omega
    rw [List.getElem_take, u32List_getElem _ k (by omega)]
    simp only [Array.set_val_eq]
    by_cases hki : k = i.val
    · subst hki
      rw [List.getElem_set_self, List.getElem_append_right (by omega)]
      simp [htake_len]
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
      rw [List.getElem_take, u32List_getElem _ k (by omega)]

@[spec]
theorem compress_block_loop0_spec (block : Array Std.U8 64#usize) (w0 : Array Std.U32 64#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.compress_block_loop0 block w0 0#usize
    ⦃ ⇓ res => ⌜ res.2 = 16#usize ∧ (u32List res.1).take 16 = whSeed (arrayBytes block) ⌝ ⦄ := by
  have hblen : (arrayBytes block).length = 64 := by simpa using arrayBytes_length block
  mvcgen -trivial [sha256.compress_block_loop0, sha256.compress_block_loop0.body]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => 64 - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => p.2.val ≤ 16 ∧
      (u32List p.1).take p.2.val =
        (List.range p.2.val).map (fun k =>
          bytesToNat (((arrayBytes block).drop (4 * k)).take 4) % Nat.pow 2 32)
  case vc6.h_inv_init =>
    simp
  all_goals try (clear hblen; scalar_tac)
  · -- loop body
    rename_i s hinv hlt j hj b0 hb0 j1 hj1 b1 hb1 j2 hj2 b2 hb2 j3 hj3 b3 hb3
      word hword i1 hi1
    rcases hinv with ⟨hle, htake⟩
    have hlt' : s.2.val < 16 := by scalar_tac
    have hj_val : j.val = 4 * s.2.val := by scalar_tac
    have hj1_val : j1.val = 4 * s.2.val + 1 := by scalar_tac
    have hj2_val : j2.val = 4 * s.2.val + 2 := by scalar_tac
    have hj3_val : j3.val = 4 * s.2.val + 3 := by scalar_tac
    have hi1_val : i1.val = s.2.val + 1 := by scalar_tac
    have hdrop4 : ((arrayBytes block).drop (4 * s.2.val)).take 4 =
        [b0.val, b1.val, b2.val, b3.val] := by
      have hg0 : b0 = block.val[4 * s.2.val]'(by rw [block.property]; simp; omega) := by
        rcases hb0 with ⟨_, h⟩; simpa [hj_val] using h
      have hg1 : b1 = block.val[4 * s.2.val + 1]'(by rw [block.property]; simp; omega) := by
        rcases hb1 with ⟨_, h⟩; simpa [hj1_val] using h
      have hg2 : b2 = block.val[4 * s.2.val + 2]'(by rw [block.property]; simp; omega) := by
        rcases hb2 with ⟨_, h⟩; simpa [hj2_val] using h
      have hg3 : b3 = block.val[4 * s.2.val + 3]'(by rw [block.property]; simp; omega) := by
        rcases hb3 with ⟨_, h⟩; simpa [hj3_val] using h
      apply List.ext_getElem
      · simp [hblen]; omega
      · intro k hk1 hk2
        simp only [List.length_cons, List.length_nil] at hk2
        rw [List.getElem_take, List.getElem_drop, arrayBytes_getElem block (4 * s.2.val + k) (by simp; omega)]
        match k with
        | 0 => simp [hg0]
        | 1 => simp [hg1]
        | 2 => simp [hg2]
        | 3 => simp [hg3]
        | k + 4 => omega
    refine ⟨⟨by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    dsimp only
    have hword' : word.val = bytesToNat [b0.val, b1.val, b2.val, b3.val] % Nat.pow 2 32 := by
      simpa [arrayBytes, Array.make, Array.from_val] using hword
    rw [hi1_val, array_set_u32List_take s.1 s.2 word (by simp; omega), htake,
        List.range_succ, List.map_append, List.map_singleton, hword', hdrop4]
  · -- loop exit
    rename_i s hinv hge
    rcases hinv with ⟨hle, htake⟩
    have heq : s.2.val = 16 := by scalar_tac
    simp only [PostCond.okAssertion]
    exact ⟨UScalar.eq_of_val_eq (by simpa using heq), by simpa [heq, whSeed] using htake⟩

@[spec]
theorem compress_block_loop1_spec (w1 : Array Std.U32 64#usize)
    (i0 : Std.Usize) (hi0 : i0 = 16#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.compress_block_loop1 w1 i0
    ⦃ ⇓ w2 => ⌜ u32List w2 = listLoop 16 64 whExtend ((u32List w1).take 16) ⌝ ⦄ := by
  mvcgen -trivial [sha256.compress_block_loop1, sha256.compress_block_loop1.body]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => 64 - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => 16 ≤ p.2.val ∧ p.2.val ≤ 64 ∧
      (u32List p.1).take p.2.val = listLoop 16 p.2.val whExtend ((u32List w1).take 16)
  case vc6.h_inv_init =>
    subst hi0
    exact ⟨by simp, by simp, by simp [listLoop_self]⟩
  all_goals
    try (first
      | decide
      | (clear hi0; rcases ‹16 ≤ _ ∧ _› with ⟨_, _, _⟩; scalar_tac))
  · -- loop body
    have hseed_len : ((u32List w1).take 16).length = 16 := by simp [u32List_length]
    rename_i s hinv hlt
      idx15 hidx15 _ w15a hw15a r7 hr7 w15b hw15b r18 hr18 w15c hw15c sh3 hsh3_val hsh3_bv _
      idx2 hidx2 _ w2a hw2a r17 hr17 w2b hw2b r19 hr19 w2c hw2c sh10 hsh10_val hsh10_bv _
      idx16 hidx16 _ w16 hw16 add1 hadd1 idx7 hidx7 _ w7 hw7 add2 hadd2 add3 hadd3
      inext hinext
    rcases hinv with ⟨h16, h64, htake⟩
    have hlt' : s.2.val < 64 := by clear htake hseed_len; scalar_tac
    have hloop_len : (listLoop 16 s.2.val whExtend ((u32List w1).take 16)).length = s.2.val := by
      rw [whSchedule_loop_length _ s.2.val h16, hseed_len]; omega
    have hget : ∀ (k : Nat) (hk : k < s.2.val),
        (s.1.val[k]'(by rw [s.1.property]; simp; omega)).val =
          listGet (listLoop 16 s.2.val whExtend ((u32List w1).take 16)) k := by
      intro k hk
      rw [listGet_eq_getElem _ k (by rw [hloop_len]; exact hk)]
      have hcast : (listLoop 16 s.2.val whExtend ((u32List w1).take 16))[k]'(by rw [hloop_len]; exact hk) =
          ((u32List s.1).take s.2.val)[k]'(by simp [u32List_length]; omega) := by
        simp only [← htake]
      rw [hcast, List.getElem_take, u32List_getElem s.1 k (by simp; omega)]
    have hw15a_eq : w15a.val = listGet (listLoop 16 s.2.val whExtend ((u32List w1).take 16)) (s.2.val - 15) := by
      have hi : idx15.val = s.2.val - 15 := by clear htake hseed_len; scalar_tac
      rcases hw15a with ⟨_, h⟩
      rw [h]; simpa [hi] using hget (s.2.val - 15) (by omega)
    have hw15b_eq : w15b.val = w15a.val := by
      rcases hw15a with ⟨_, ha⟩; rcases hw15b with ⟨_, hb⟩; rw [ha, hb]
    have hw15c_eq : w15c.val = w15a.val := by
      rcases hw15a with ⟨_, ha⟩; rcases hw15c with ⟨_, hc⟩; rw [ha, hc]
    have hw2a_eq : w2a.val = listGet (listLoop 16 s.2.val whExtend ((u32List w1).take 16)) (s.2.val - 2) := by
      have hi : idx2.val = s.2.val - 2 := by clear htake hseed_len; scalar_tac
      rcases hw2a with ⟨_, h⟩
      rw [h]; simpa [hi] using hget (s.2.val - 2) (by omega)
    have hw2b_eq : w2b.val = w2a.val := by
      rcases hw2a with ⟨_, ha⟩; rcases hw2b with ⟨_, hb⟩; rw [ha, hb]
    have hw2c_eq : w2c.val = w2a.val := by
      rcases hw2a with ⟨_, ha⟩; rcases hw2c with ⟨_, hc⟩; rw [ha, hc]
    have hw16_eq : w16.val = listGet (listLoop 16 s.2.val whExtend ((u32List w1).take 16)) (s.2.val - 16) := by
      have hi : idx16.val = s.2.val - 16 := by clear htake hseed_len; scalar_tac
      rcases hw16 with ⟨_, h⟩
      rw [h]; simpa [hi] using hget (s.2.val - 16) (by omega)
    have hw7_eq : w7.val = listGet (listLoop 16 s.2.val whExtend ((u32List w1).take 16)) (s.2.val - 7) := by
      have hi : idx7.val = s.2.val - 7 := by clear htake hseed_len; scalar_tac
      rcases hw7 with ⟨_, h⟩
      rw [h]; simpa [hi] using hget (s.2.val - 7) (by omega)
    have hsh3_eq : sh3.val = w15a.val >>> 3 := by
      rw [hsh3_val, hw15c_eq]; rfl
    have hsh10_eq : sh10.val = w2a.val >>> 10 := by
      rw [hsh10_val, hw2c_eq]; rfl
    let L := listLoop 16 s.2.val whExtend ((u32List w1).take 16)
    have hval_add3 : add3.val =
        ((((listGet L (s.2.val - 16) +
          (bits bne (bits bne (whRot (listGet L (s.2.val - 15)) 7)
                              (whRot (listGet L (s.2.val - 15)) 18))
                    (listGet L (s.2.val - 15) >>> 3))) % Nat.pow 2 32) +
          listGet L (s.2.val - 7)) % Nat.pow 2 32 +
          (bits bne (bits bne (whRot (listGet L (s.2.val - 2)) 17)
                              (whRot (listGet L (s.2.val - 2)) 19))
                    (listGet L (s.2.val - 2) >>> 10))) % Nat.pow 2 32 := by
      simp only [hadd3, hadd2, hadd1, u32_xor_val, hr7, hr18, hsh3_eq, hr17, hr19, hsh10_eq,
        hw15b_eq, hw2b_eq, hw15a_eq, hw2a_eq, hw16_eq, hw7_eq, bits_bne_eq, L]
      rfl
    have hinext_val : inext.val = s.2.val + 1 := by clear htake hseed_len; scalar_tac
    refine ⟨⟨by simp; omega, by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    dsimp only
    rw [hinext_val, array_set_u32List_take s.1 s.2 add3 (by simp; omega), htake,
        listLoop_succ 16 s.2.val h16]
    unfold whExtend WaystoneHash.extend
    rw [hval_add3]
    rfl
  · -- loop exit
    rename_i s hinv hge
    rcases hinv with ⟨_, h64, htake⟩
    have heq : s.2.val = 64 := by clear htake; scalar_tac
    rw [heq] at htake
    rw [List.take_of_length_le (by rw [u32List_length]; decide)] at htake
    simp only [PostCond.okAssertion]
    exact htake

@[spec]
theorem compress_block_loop2_spec (w : Array Std.U32 64#usize)
    (a0 b0 c0 d0 e0 f0 g0 h0 : Std.U32) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.compress_block_loop2 w a0 b0 c0 d0 e0 f0 g0 h0 0#usize
    ⦃ ⇓ res => ⌜
      [res.1.val, res.2.1.val, res.2.2.1.val, res.2.2.2.1.val,
       res.2.2.2.2.1.val, res.2.2.2.2.2.1.val, res.2.2.2.2.2.2.1.val, res.2.2.2.2.2.2.2.val] =
      listLoop 0 64 (whRound whConstants (u32List w))
        [a0.val, b0.val, c0.val, d0.val, e0.val, f0.val, g0.val, h0.val] ⌝ ⦄ := by
  mvcgen -trivial [sha256.compress_block_loop2, sha256.compress_block_loop2.body]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun s => 64 - s.2.2.2.2.2.2.2.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun s => s.2.2.2.2.2.2.2.2.val ≤ 64 ∧
      [s.1.val, s.2.1.val, s.2.2.1.val, s.2.2.2.1.val,
       s.2.2.2.2.1.val, s.2.2.2.2.2.1.val, s.2.2.2.2.2.2.1.val, s.2.2.2.2.2.2.2.1.val] =
      listLoop 0 s.2.2.2.2.2.2.2.2.val (whRound whConstants (u32List w))
        [a0.val, b0.val, c0.val, d0.val, e0.val, f0.val, g0.val, h0.val]
  case vc6.h_inv_init =>
    exact ⟨by simp, by simp [listLoop_self]⟩
  all_goals try (first | decide | scalar_tac)
  · -- loop body
    rename_i s hinv hlt
      re6 hre6 re11 hre11 re25 hre25
      t1a ht1a t1b ht1b kr hkr t1c ht1c wr hwr temp1 htemp1
      ra2 hra2 ra13 hra13 ra22 hra22
      temp2 htemp2 e1 he1 a1 ha1 r1 hr1
    rcases hinv with ⟨h64, hstate⟩
    have hlt' : s.2.2.2.2.2.2.2.2.val < 64 := by clear hstate; scalar_tac
    have hr1_val : r1.val = s.2.2.2.2.2.2.2.2.val + 1 := by clear hstate; scalar_tac
    have hkr_eq : kr.val = listGet whConstants s.2.2.2.2.2.2.2.2.val := by
      rcases hkr with ⟨_, h⟩
      rw [listGet_eq_getElem _ _ (by rw [whConstants_length]; exact hlt')]
      have hgetK := u32List_getElem sha256.SHA256_K s.2.2.2.2.2.2.2.2.val (by simp; omega)
      have hcast : whConstants[s.2.2.2.2.2.2.2.2.val]'(by rw [whConstants_length]; exact hlt') =
          (u32List sha256.SHA256_K)[s.2.2.2.2.2.2.2.2.val]'(by rw [u32List_length]; simp; omega) := by
        simp only [whConstants_eq]
      rw [hcast, hgetK, h]
    have hwr_eq : wr.val = listGet (u32List w) s.2.2.2.2.2.2.2.2.val := by
      rcases hwr with ⟨_, h⟩
      rw [listGet_eq_getElem _ _ (by rw [u32List_length]; simp; omega),
          u32List_getElem _ _ (by simp; omega), h]
    have hmaj_eq :
        (((s.1 &&& s.2.1) ^^^ (s.1 &&& s.2.2.1)) ^^^ (s.2.1 &&& s.2.2.1)).val =
        bits bne (bits bne (bits and s.1.val s.2.1.val) (bits and s.2.1.val s.2.2.1.val))
          (bits and s.2.2.1.val s.1.val) := by
      have hbv : (((s.1 &&& s.2.1) ^^^ (s.1 &&& s.2.2.1)) ^^^ (s.2.1 &&& s.2.2.1)).bv =
          (((s.1.bv &&& s.2.1.bv) ^^^ (s.2.1.bv &&& s.2.2.1.bv)) ^^^ (s.2.2.1.bv &&& s.1.bv)) := by
        simp only [UScalar.bv_xor, UScalar.bv_and]
        exact bv32_maj_comm s.1.bv s.2.1.bv s.2.2.1.bv
      change (((s.1 &&& s.2.1) ^^^ (s.1 &&& s.2.2.1)) ^^^ (s.2.1 &&& s.2.2.1)).bv.toNat = _
      rw [hbv, BitVec.toNat_xor, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_and]
      simp only [bits_bne_eq, bits_and_eq]
      rfl
    refine ⟨⟨by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    rw [hr1_val, listLoop_succ 0 _ (Nat.zero_le _), ← hstate]
    unfold whRound WaystoneHash.round
    simp only [listGet, List.nil_append, List.cons_append]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl
      (congrArg₂ List.cons rfl (congrArg₂ List.cons ?_ rfl))))
    · -- a1
      simp only [ha1, htemp1, htemp2, ht1c, ht1b, ht1a, u32_xor_val, u32_and_val, u32_not_val,
        hre6, hre11, hre25, hra2, hra13, hra22, hkr_eq, hwr_eq, hmaj_eq, bits_bne_eq, bits_and_eq]
      rfl
    · -- e1
      simp only [he1, htemp1, ht1c, ht1b, ht1a, u32_xor_val, u32_and_val, u32_not_val,
        hre6, hre11, hre25, hkr_eq, hwr_eq, bits_bne_eq, bits_and_eq]
      rfl
  · -- loop exit
    rename_i s hinv hge
    rcases hinv with ⟨h64, hstate⟩
    have hge' : ¬ s.2.2.2.2.2.2.2.2.val < 64 := by
      intro hlt; exact hge (by simpa [UScalar.lt_equiv] using hlt)
    have heq : s.2.2.2.2.2.2.2.2.val = 64 := by omega
    simp only [PostCond.okAssertion]
    rw [heq] at hstate
    exact hstate

theorem array_update_flat_spec {T : Type} {N : Std.Usize} (a : Array T N) (i : Std.Usize)
    (v : T) (hi : i.val < N.val) :
    ⦃ ⌜ True ⌝ ⦄
    Array.update a i v
    ⦃ ⇓ out => ⌜ out.val = a.val.set i.val v ⌝ ⦄ := by
  mvcgen
  · simp [Array.set_val_eq]
  · rename_i h_oob; exfalso; rw [Array.length, a.property] at h_oob; omega

/-- Theorem 8a: `sha256::compress_block` matches `WaystoneHash.compress` word-for-word. -/
@[spec]
theorem compress_block_spec (state : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.compress_block state block
    ⦃ ⇓ out => ⌜ u32List out = whCompress (u32List state) (arrayBytes block) ⌝ ⦄ := by
  have hslen : state.val.length = 8 := by simp [state.property]
  mvcgen -trivial [sha256.compress_block, -Array.update_spec.mvcgen_spec, array_update_flat_spec]
  all_goals try (first | decide | (intro _; decide) | (exfalso; rename_i h_oob; simp [Array.property] at h_oob))
  · -- hi0 precondition for compress_block_loop1
    rename_i _ _ _ hp
    exact hp.1
  · -- main postcondition
    rename_i w0 hw0 p0 hp0 w2 hw2
      a ha b hb c hc d hd e he f hf g hg h hh
      res hres
      s0 hs0 add0 hadd0 st1 hst1
      s1 hs1 add1 hadd1 st2 hst2
      s2 hs2 add2 hadd2 st3 hst3
      s3 hs3 add3 hadd3 st4 hst4
      s4 hs4 add4 hadd4 st5 hst5
      s5 hs5 add5 hadd5 st6 hst6
      s6 hs6 add6 hadd6 st7 hst7
      s7 hs7 add7 hadd7 st8
    intro hst8
    have hw2_sched : u32List w2 = whSchedule (arrayBytes block) := by
      rw [hw2, hp0.2, whSchedule_eq]
    have hst_list : u32List state =
        [a.val, b.val, c.val, d.val, e.val, f.val, g.val, h.val] := by
      have ha' : a = state.val[0]'(by omega) := by rcases ha with ⟨_, h'⟩; simpa using h'
      have hb' : b = state.val[1]'(by omega) := by rcases hb with ⟨_, h'⟩; simpa using h'
      have hc' : c = state.val[2]'(by omega) := by rcases hc with ⟨_, h'⟩; simpa using h'
      have hd' : d = state.val[3]'(by omega) := by rcases hd with ⟨_, h'⟩; simpa using h'
      have he' : e = state.val[4]'(by omega) := by rcases he with ⟨_, h'⟩; simpa using h'
      have hf' : f = state.val[5]'(by omega) := by rcases hf with ⟨_, h'⟩; simpa using h'
      have hg' : g = state.val[6]'(by omega) := by rcases hg with ⟨_, h'⟩; simpa using h'
      have hh' : h = state.val[7]'(by omega) := by rcases hh with ⟨_, h'⟩; simpa using h'
      apply List.ext_getElem
      · simp [u32List_length]
      · intro k hk1 hk2
        rw [u32List_getElem state k (by rw [u32List_length] at hk1; exact hk1)]
        match k with
        | 0 => simp [ha']
        | 1 => simp [hb']
        | 2 => simp [hc']
        | 3 => simp [hd']
        | 4 => simp [he']
        | 5 => simp [hf']
        | 6 => simp [hg']
        | 7 => simp [hh']
        | k + 8 => simp [u32List_length] at hk1
    have hs0_eq : s0 = a := by rcases hs0 with ⟨_, h1⟩; rcases ha with ⟨_, h2⟩; rw [h1, h2]
    have hs1_eq : s1 = b := by
      rcases hs1 with ⟨_, h1⟩; rcases hb with ⟨_, h2⟩
      rw [h1]; simp [hst1, h2]
    have hs2_eq : s2 = c := by
      rcases hs2 with ⟨_, h1⟩; rcases hc with ⟨_, h2⟩
      rw [h1]; simp [hst2, hst1, h2]
    have hs3_eq : s3 = d := by
      rcases hs3 with ⟨_, h1⟩; rcases hd with ⟨_, h2⟩
      rw [h1]; simp [hst3, hst2, hst1, h2]
    have hs4_eq : s4 = e := by
      rcases hs4 with ⟨_, h1⟩; rcases he with ⟨_, h2⟩
      rw [h1]; simp [hst4, hst3, hst2, hst1, h2]
    have hs5_eq : s5 = f := by
      rcases hs5 with ⟨_, h1⟩; rcases hf with ⟨_, h2⟩
      rw [h1]; simp [hst5, hst4, hst3, hst2, hst1, h2]
    have hs6_eq : s6 = g := by
      rcases hs6 with ⟨_, h1⟩; rcases hg with ⟨_, h2⟩
      rw [h1]; simp [hst6, hst5, hst4, hst3, hst2, hst1, h2]
    have hs7_eq : s7 = h := by
      rcases hs7 with ⟨_, h1⟩; rcases hh with ⟨_, h2⟩
      rw [h1]; simp [hst7, hst6, hst5, hst4, hst3, hst2, hst1, h2]
    have hst8_list : u32List st8 =
        [add0.val, add1.val, add2.val, add3.val, add4.val, add5.val, add6.val, add7.val] := by
      apply List.ext_getElem
      · simp [u32List_length]
      · intro k hk1 hk2
        rw [u32List_getElem st8 k (by rw [u32List_length] at hk1; exact hk1)]
        simp only [hst8, hst7, hst6, hst5, hst4, hst3, hst2, hst1]
        match k with
        | 0 => simp [hslen]
        | 1 => simp [hslen]
        | 2 => simp [hslen]
        | 3 => simp [hslen]
        | 4 => simp [hslen]
        | 5 => simp [hslen]
        | 6 => simp [hslen]
        | 7 => simp
        | k + 8 => simp [u32List_length] at hk1
    rw [hst8_list, whCompress_eq, hst_list, ← hw2_sched, ← hres]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left,
      hadd0, hadd1, hadd2, hadd3, hadd4, hadd5, hadd6, hadd7,
      hs0_eq, hs1_eq, hs2_eq, hs3_eq, hs4_eq, hs5_eq, hs6_eq, hs7_eq]

end Secp521r1LeanCheck.Verification
