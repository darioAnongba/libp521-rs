import Secp521r1LeanCheck.Verification.WaystoneHashEquiv

set_option exponentiation.threshold 600
set_option linter.deprecated.syntax false

namespace Secp521r1LeanCheck.Verification

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open Std.Do WP RustM
open secp521r1_lean_check

/-!
# Streaming SHA-256, `MIDSTATE_CHALLENGE`, and `challenge` equivalence

Proves that `Sha256::new`, `Sha256::from_midstate`, `Sha256::update_const`,
`Sha256::update`, `Sha256::finalize`, `tagged_midstate`, `MIDSTATE_CHALLENGE`,
and `sha256::challenge` match `WaystoneHash.digest` and
`WaystoneWire.challenge` exactly.
-/

/-! ## Part 1: Pure list lemmas for `whBlocks`, `whPad`, `whDigest`, and `waystoneTag` -/

lemma listLoop_congr (lo hi : Nat) (f g : List Nat → Nat → List Nat) (init : List Nat)
    (hfg : ∀ st i, lo ≤ i → i < hi → f st i = g st i) :
    listLoop lo hi f init = listLoop lo hi g init := by
  unfold listLoop
  have hfold : ∀ (l : List Nat), (∀ y ∈ l, ∀ st, f st y = g st y) →
      ∀ acc, l.foldl f acc = l.foldl g acc := by
    intro l hl
    induction l with
    | nil => intro acc; rfl
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [hl y (by simp) acc]
      exact ih (fun z hz st => hl z (by simp [hz]) st) (g acc y)
  apply hfold
  intro y hy st
  rw [List.mem_range'] at hy
  rcases hy with ⟨k, hk, rfl⟩
  simpa using hfg st (lo + k) (by omega) (by omega)

lemma whBlocks_eq (padded : List Nat) :
    whBlocks padded =
      listLoop 0 (padded.length / 64)
        (fun st i => whCompress st ((padded.drop (64 * i)).take 64)) whInitial := by
  unfold whBlocks WaystoneHash.blocks whInitial whCompress
  apply listLoop_congr
  intro st i _ _
  dsimp only [id]
  congr 1
  change (padded.drop (64 * i)).take (64 * i + 64 - 64 * i) = (padded.drop (64 * i)).take 64
  rw [show 64 * i + 64 - 64 * i = 64 by omega]

lemma whBlocks_nil : whBlocks [] = whInitial := by
  rw [whBlocks_eq]
  simp [listLoop_self]

lemma whCompress_length (st b : List Nat) (hst : st.length = 8) :
    (whCompress st b).length = 8 := by
  rw [whCompress_eq]
  have hloop : ∀ k, (listLoop 0 k (whRound whConstants (whSchedule b)) st).length = 8 := by
    intro k
    induction k with
    | zero => rw [listLoop_self]; exact hst
    | succ m ih =>
      rw [listLoop_succ 0 m (Nat.zero_le _)]
      simp [whRound, WaystoneHash.round]
  simp [hst, hloop 64]

lemma whInitial_length : whInitial.length = 8 := by
  rw [← whInitial_eq, u32List_length]; decide

lemma whBlocks_length (padded : List Nat) : (whBlocks padded).length = 8 := by
  rw [whBlocks_eq]
  generalize padded.length / 64 = n
  induction n with
  | zero => rw [listLoop_self]; exact whInitial_length
  | succ k ih =>
    rw [listLoop_succ 0 k (Nat.zero_le _)]
    exact whCompress_length _ _ ih

lemma whBlocks_append_block (p b : List Nat) (hp : p.length % 64 = 0) (hb : b.length = 64) :
    whBlocks (p ++ b) = whCompress (whBlocks p) b := by
  rw [whBlocks_eq (p ++ b), whBlocks_eq p]
  have hdiv : (p ++ b).length / 64 = p.length / 64 + 1 := by
    rw [List.length_append, hb]; omega
  rw [hdiv, listLoop_succ 0 (p.length / 64) (Nat.zero_le _)]
  have hlast : (((p ++ b).drop (64 * (p.length / 64))).take 64) = b := by
    have hmul : 64 * (p.length / 64) = p.length := by omega
    rw [hmul, List.drop_left, List.take_of_length_le (by omega)]
  rw [hlast]
  congr 1
  apply listLoop_congr
  intro st i _ hi
  have hle : 64 * i + 64 ≤ p.length := by omega
  have hdrop : (p ++ b).drop (64 * i) = p.drop (64 * i) ++ b :=
    List.drop_append_of_le_length (by omega)
  rw [hdrop, List.take_append_of_le_length (by rw [List.length_drop]; omega)]

lemma whPad_split_lt56 (input : List Nat) (hr : input.length % 64 < 56) :
    whPad input =
      input.take (input.length - input.length % 64) ++
        (input.drop (input.length - input.length % 64) ++ [128] ++
          List.replicate (55 - input.length % 64) 0 ++
          waystoneBigEndian 8 (8 * input.length)) := by
  unfold whPad WaystoneHash.pad
  have hzeros : (119 - input.length % 64) % 64 = 55 - input.length % 64 := by omega
  change ((input ++ List.replicate 1 128) ++ List.replicate ((119 - input.length % 64) % 64) 0) ++
      waystoneBigEndian 8 (8 * input.length) = _
  rw [hzeros]
  simp only [← List.append_assoc, List.take_append_drop, List.replicate_one]

lemma whPad_split_ge56 (input : List Nat) (hr : 56 ≤ input.length % 64) :
    whPad input =
      (input.take (input.length - input.length % 64) ++
        (input.drop (input.length - input.length % 64) ++ [128] ++
          List.replicate (63 - input.length % 64) 0)) ++
      (List.replicate 56 0 ++ waystoneBigEndian 8 (8 * input.length)) := by
  unfold whPad WaystoneHash.pad
  have hlt64 : input.length % 64 < 64 := Nat.mod_lt _ (by decide)
  have hzeros : (119 - input.length % 64) % 64 = (63 - input.length % 64) + 56 := by omega
  change ((input ++ List.replicate 1 128) ++ List.replicate ((119 - input.length % 64) % 64) 0) ++
      waystoneBigEndian 8 (8 * input.length) = _
  rw [hzeros, List.replicate_add]
  simp only [← List.append_assoc, List.take_append_drop, List.replicate_one]

lemma whDigest_eq_foldl (input : List Nat) :
    whDigest input =
      (whBlocks (whPad input)).foldl (fun out x => out ++ waystoneBigEndian 4 x) [] := by
  rfl

lemma foldl_be4_length (ws : List Nat) (acc : List Nat) :
    (ws.foldl (fun out x => out ++ waystoneBigEndian 4 x) acc).length = acc.length + 4 * ws.length := by
  induction ws generalizing acc with
  | nil => simp
  | cons w tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, waystoneBigEndian_length]
    omega

lemma whDigest_length (input : List Nat) : (whDigest input).length = 32 := by
  rw [whDigest_eq_foldl, foldl_be4_length, whBlocks_length]; rfl

/-- The ASCII challenge tag `"secp521r1-schnorr/challenge"` from `WaystoneWire.tag`. -/
noncomputable def waystoneTag : List Nat :=
  WaystoneWire.tag id Nat.add Nat.mul Nat.div Nat.mod [] (fun b => [b]) List.append

lemma waystoneTag_eq :
    [115, 101, 99, 112, 53, 50, 49, 114, 49, 45, 115, 99, 104, 110, 111, 114, 114, 47,
     99, 104, 97, 108, 108, 101, 110, 103, 101] = waystoneTag := by
  unfold waystoneTag WaystoneWire.tag
  change _ = waystoneBigEndian 27 (WaystoneWire.tagWord id Nat.add Nat.mul)
  have htw : WaystoneWire.tagWord id Nat.add Nat.mul =
      0x7365637035323172312d7363686e6f72722f6368616c6c656e6765 := by decide
  rw [htw]
  repeat rw [waystoneBigEndian_succ]
  rw [waystoneBigEndian_zero]
  decide

/-! ## Part 2: Streaming `Sha256` invariant and `new` / `from_midstate` / `update_const` / `update` -/

/-- Streaming invariant connecting a Rust `Sha256` state to the absorbed byte sequence. -/
def Sha256Inv (h : sha256.Sha256) (absorbed : List Nat) : Prop :=
  absorbed.length < 2 ^ 61 ∧
  h.buf_len.val = absorbed.length % 64 ∧
  h.total_len.val = absorbed.length ∧
  (arrayBytes h.buf).take h.buf_len.val = absorbed.drop (absorbed.length - h.buf_len.val) ∧
  u32List h.state = whBlocks (absorbed.take (absorbed.length - h.buf_len.val))

lemma arrayBytes_set_take {N : Std.Usize} (a : Array Std.U8 N) (i : Std.Usize) (b : Std.U8)
    (hi : i.val < N.val) :
    (arrayBytes (a.set i b)).take (i.val + 1) = (arrayBytes a).take i.val ++ [b.val] := by
  have hlen : (arrayBytes (a.set i b)).length = N.val := arrayBytes_length _
  have hlen' : (arrayBytes a).length = N.val := arrayBytes_length _
  have htake_len : ((arrayBytes a).take i.val).length = i.val := by simp [hlen']; omega
  apply List.ext_getElem
  · simp [hlen, hlen']; omega
  · intro k hk1 hk2
    have hk_lt : k < i.val + 1 := by simp [hlen] at hk1; omega
    rw [List.getElem_take, arrayBytes_getElem _ k (by omega)]
    simp only [Array.set_val_eq]
    by_cases hki : k = i.val
    · subst hki
      rw [List.getElem_set_self, List.getElem_append_right (by omega)]
      simp [htake_len]
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
      rw [List.getElem_take, arrayBytes_getElem _ k (by omega)]

lemma arrayBytes_set_val_take {N : Std.Usize} (a a' : Array Std.U8 N) (i : Nat) (b : Std.U8)
    (hi : i < N.val) (hset : a'.val = a.val.set i b) :
    (arrayBytes a').take (i + 1) = (arrayBytes a).take i ++ [b.val] := by
  have hlen : (arrayBytes a').length = N.val := arrayBytes_length _
  have hlen' : (arrayBytes a).length = N.val := arrayBytes_length _
  have htake_len : ((arrayBytes a).take i).length = i := by simp [hlen']; omega
  apply List.ext_getElem
  · simp [hlen, hlen']; omega
  · intro k hk1 hk2
    have hk_lt : k < i + 1 := by simp [hlen] at hk1; omega
    rw [List.getElem_take, arrayBytes_getElem _ k (by omega)]
    simp only [hset]
    by_cases hki : k = i
    · subst hki
      rw [List.getElem_set_self, List.getElem_append_right (by omega)]
      simp [htake_len]
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
      rw [List.getElem_take, arrayBytes_getElem _ k (by omega)]

@[spec]
theorem sha256_new_spec :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.new
    ⦃ ⇓ h => ⌜ Sha256Inv h [] ⌝ ⦄ := by
  mvcgen [sha256.Sha256.new]
  refine ⟨by decide, by simp, by simp, by simp, ?_⟩
  simp [whInitial_eq, whBlocks_nil]

@[spec]
theorem sha256_from_midstate_spec (st : Array Std.U32 8#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.from_midstate st
    ⦃ ⇓ h => ⌜ h.state = st ∧ h.buf_len = 0#usize ∧ h.total_len = 64#u64 ⌝ ⦄ := by
  mvcgen [sha256.Sha256.from_midstate]

lemma sha256_inv_of_midstate (h : sha256.Sha256) (pfx : List Nat)
    (hpfx : pfx.length = 64) (hst : u32List h.state = whBlocks pfx)
    (hbl : h.buf_len = 0#usize) (htl : h.total_len = 64#u64) :
    Sha256Inv h pfx := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp [hbl, hpfx]
  · simp [htl, hpfx]
  · simp [hbl, hpfx]
  · simp only [hbl, show (0#usize).val = 0 by decide, Nat.sub_zero, List.take_length]
    exact hst

private theorem array_index_mut_usize_total {α : Type u} {n : Std.Usize}
    (v : Array α n) (i : Std.Usize) (hi : i.val < n.val) :
    ⦃ ⌜ True ⌝ ⦄
    Array.index_mut_usize v i
    ⦃ ⇓ p => ⌜ p.2 = v.set i ⌝ ⦄ := by
  mvcgen [Array.index_mut_usize]
  · rename_i _ _ ha; exact ha.2.2
  · rename_i h_oob; exfalso; simp [Array.length, v.property] at h_oob; omega

private lemma sha256_step_byte (st : Array Std.U32 8#usize) (buf : Array Std.U8 64#usize)
    (buf_len : Std.Usize) (total_len : Std.U64) (absorbed : List Nat) (b : Std.U8)
    (hinv : Sha256Inv ⟨st, buf, buf_len, total_len⟩ absorbed)
    (hlen_lt : absorbed.length + 1 < 2 ^ 61) :
    (buf_len.val + 1 = 64 →
      ∀ st', u32List st' = whCompress (u32List st) (arrayBytes (buf.set buf_len b)) →
      Sha256Inv ⟨st', buf.set buf_len b, 0#usize, Aeneas.Std.U64.wrapping_add total_len 1#u64⟩
        (absorbed ++ [b.val])) ∧
    (buf_len.val + 1 ≠ 64 →
      ∀ bl' : Std.Usize, bl'.val = buf_len.val + 1 →
      Sha256Inv ⟨st, buf.set buf_len b, bl', Aeneas.Std.U64.wrapping_add total_len 1#u64⟩
        (absorbed ++ [b.val])) := by
  rcases hinv with ⟨h61, hbl, htl, hbuf, hst⟩
  dsimp only at hbl htl hbuf hst
  have hbl64 : buf_len.val < 64 := by rw [hbl]; exact Nat.mod_lt _ (by decide)
  have hadd_tl : (Aeneas.Std.U64.wrapping_add total_len 1#u64).val = absorbed.length + 1 := by
    rw [u64_wrapping_add_val, htl, show (1#u64).val = 1 by decide]
    exact Nat.mod_eq_of_lt (by change absorbed.length + 1 < 2 ^ 64; omega)
  have hbuf_set : (arrayBytes (buf.set buf_len b)).take (buf_len.val + 1) =
      absorbed.drop (absorbed.length - buf_len.val) ++ [b.val] := by
    rw [arrayBytes_set_take buf buf_len b (by simp; omega), hbuf]
  constructor
  · intro h64 st' hst'
    have hmod0 : (absorbed ++ [b.val]).length % 64 = 0 := by
      rw [List.length_append, List.length_singleton]; omega
    have hfull : arrayBytes (buf.set buf_len b) = absorbed.drop (absorbed.length - buf_len.val) ++ [b.val] := by
      rw [← hbuf_set, h64, List.take_of_length_le (by rw [arrayBytes_length]; decide)]
    have hpfx_mod : (absorbed.take (absorbed.length - buf_len.val)).length % 64 = 0 := by
      rw [List.length_take]; omega
    have hblock_len : (absorbed.drop (absorbed.length - buf_len.val) ++ [b.val]).length = 64 := by
      rw [List.length_append, List.length_drop, List.length_singleton]; omega
    refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · simpa using hmod0.symm
    · simp [hadd_tl]
    · simp [List.drop_of_length_le]
    · simp only [show (0#usize).val = 0 by decide, Nat.sub_zero, List.take_length]
      rw [hst', hst, hfull, ← whBlocks_append_block _ _ hpfx_mod hblock_len]
      rw [← List.append_assoc, List.take_append_drop]
  · intro hne bl' hbl'
    have hlt64 : buf_len.val + 1 < 64 := by omega
    have hmod : (absorbed ++ [b.val]).length % 64 = buf_len.val + 1 := by
      rw [List.length_append, List.length_singleton]; omega
    have hsub : (absorbed ++ [b.val]).length - (buf_len.val + 1) = absorbed.length - buf_len.val := by
      rw [List.length_append, List.length_singleton]; omega
    refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
    · rw [hbl', hmod]
    · simp [hadd_tl]
    · rw [hbl', hsub, hbuf_set]
      rw [List.drop_append_of_le_length (by omega)]
    · rw [hbl', hsub, hst]
      rw [List.take_append_of_le_length (by omega)]

private lemma lt64_of_eq_mod64 {a b : Nat} (h : a = b % 64) : a < 64 :=
  h.symm ▸ Nat.mod_lt b (by decide)

theorem sha256_update_const_spec (h0 : sha256.Sha256) (data : Slice Std.U8)
    (absorbed : List Nat) (hinv0 : Sha256Inv h0 absorbed)
    (hbound : absorbed.length + data.val.length < 2 ^ 61) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.update_const h0 data
    ⦃ ⇓ h => ⌜ Sha256Inv h (absorbed ++ sliceBytes data) ⌝ ⦄ := by
  mvcgen -trivial [sha256.Sha256.update_const, sha256.Sha256.update_const_loop,
    sha256.Sha256.update_const_loop.body,
    -Array.index_mut_usize_spec.mvcgen_spec, array_index_mut_usize_total]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => data.val.length - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => p.2.val ≤ data.val.length ∧
      Sha256Inv p.1 (absorbed ++ (sliceBytes data).take p.2.val)
  case vc6.h_inv_init =>
    exact ⟨Nat.zero_le _, by simpa using hinv0⟩
  -- Close all overflow/OOB panic goals + array_index_mut_usize precondition automatically
  all_goals try (
    first
    | (rename_i s hinv _ _ _; rcases hinv.2 with ⟨_, hbl, _, _, _⟩
       simpa using lt64_of_eq_mod64 hbl)
    | (exfalso
       rcases ‹_ ≤ data.val.length ∧ _› with ⟨_, hinv_s⟩
       rcases hinv_s with ⟨_, hbl, _, _, _⟩
       have hbl64 := lt64_of_eq_mod64 hbl
       have hmax : data.val.length ≤ Usize.max := data.property
       clear hinv0 hbound; scalar_tac))
  · -- i2 = 64 branch: loop invariant + termination
    rename_i s hinv hlt b hb pair hpair bl1 hbl1 tl1 htl1 h64 a2 st1 hst1 off1 hoff1
    rcases hinv with ⟨hoff_le, hinv_s⟩
    have hlt' : s.2.val < data.val.length := by simpa [UScalar.lt_equiv, Slice.len_val] using hlt
    have hb_eq : b.val = (sliceBytes data)[s.2.val]'(by rw [sliceBytes_length]; exact hlt') := by
      rcases hb with ⟨_, h⟩; rw [h, sliceBytes_getElem]
    have htake_succ : absorbed ++ (sliceBytes data).take (s.2.val + 1) =
        (absorbed ++ (sliceBytes data).take s.2.val) ++ [b.val] := by
      rw [List.take_succ_eq_append_getElem (by rw [sliceBytes_length]; exact hlt'),
          ← hb_eq, List.append_assoc]
    have hbl1_val : bl1.val = s.1.buf_len.val + 1 := by clear hinv0 hinv_s; scalar_tac
    have h64' : s.1.buf_len.val + 1 = 64 := by
      have : bl1.val = 64 := by simp [h64]
      omega
    have htl1_eq : tl1 = Aeneas.Std.U64.wrapping_add s.1.total_len 1#u64 := by
      apply UScalar.eq_of_val_eq
      rw [htl1, u64_wrapping_add_val]
    have hback : a2 = s.1.buf.set s.1.buf_len b := by
      change pair.2 b = s.1.buf.set s.1.buf_len b
      rw [hpair]
    have hlen_lt : (absorbed ++ (sliceBytes data).take s.2.val).length + 1 < 2 ^ 61 := by
      simp [sliceBytes_length]; omega
    have hoff1_val : off1.val = s.2.val + 1 := by clear hinv0 hinv_s; scalar_tac
    refine ⟨⟨by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    dsimp only
    rw [hoff1_val, htake_succ, htl1_eq, hback]
    exact (sha256_step_byte s.1.state s.1.buf s.1.buf_len s.1.total_len _ b hinv_s hlen_lt).1
      h64' st1 (by simpa [hback] using hst1)
  · -- i2 ≠ 64 branch: loop invariant + termination
    rename_i s hinv hlt b hb pair hpair bl1 hbl1 tl1 htl1 hne64 a2 off1 hoff1
    rcases hinv with ⟨hoff_le, hinv_s⟩
    have hlt' : s.2.val < data.val.length := by simpa [UScalar.lt_equiv, Slice.len_val] using hlt
    have hb_eq : b.val = (sliceBytes data)[s.2.val]'(by rw [sliceBytes_length]; exact hlt') := by
      rcases hb with ⟨_, h⟩; rw [h, sliceBytes_getElem]
    have htake_succ : absorbed ++ (sliceBytes data).take (s.2.val + 1) =
        (absorbed ++ (sliceBytes data).take s.2.val) ++ [b.val] := by
      rw [List.take_succ_eq_append_getElem (by rw [sliceBytes_length]; exact hlt'),
          ← hb_eq, List.append_assoc]
    have hbl1_val : bl1.val = s.1.buf_len.val + 1 := by clear hinv0 hinv_s; scalar_tac
    have hne64' : s.1.buf_len.val + 1 ≠ 64 := by
      intro h; exact hne64 (UScalar.eq_of_val_eq (by simpa [hbl1_val] using h))
    have htl1_eq : tl1 = Aeneas.Std.U64.wrapping_add s.1.total_len 1#u64 := by
      apply UScalar.eq_of_val_eq
      rw [htl1, u64_wrapping_add_val]
    have hback : a2 = s.1.buf.set s.1.buf_len b := by
      change pair.2 b = s.1.buf.set s.1.buf_len b
      rw [hpair]
    have hlen_lt : (absorbed ++ (sliceBytes data).take s.2.val).length + 1 < 2 ^ 61 := by
      simp [sliceBytes_length]; omega
    have hoff1_val : off1.val = s.2.val + 1 := by clear hinv0 hinv_s; scalar_tac
    refine ⟨⟨by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    dsimp only
    rw [hoff1_val, htake_succ, htl1_eq, hback]
    exact (sha256_step_byte s.1.state s.1.buf s.1.buf_len s.1.total_len _ b hinv_s hlen_lt).2
      hne64' bl1 hbl1_val
  · -- loop exit
    rename_i s hinv hge
    rcases hinv with ⟨hoff_le, hinv_s⟩
    have hge' : ¬ s.2.val < data.val.length := by
      intro hlt; exact hge (by simpa [UScalar.lt_equiv, Slice.len_val] using hlt)
    have heq : s.2.val = data.val.length := by omega
    rw [heq, ← sliceBytes_length, List.take_length] at hinv_s
    exact hinv_s

theorem sha256_update_loop_spec (st0 : Array Std.U32 8#usize) (data : Slice Std.U8)
    (off0 : Std.Usize) (pfx : List Nat)
    (hoff0 : off0.val ≤ data.val.length)
    (hpfx_mod : pfx.length % 64 = 0)
    (hst0 : u32List st0 = whBlocks pfx) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.update_loop st0 data off0
    ⦃ ⇓ res => ⌜
      off0.val ≤ res.2.val ∧ res.2.val ≤ data.val.length ∧
      data.val.length - res.2.val < 64 ∧
      (res.2.val - off0.val) % 64 = 0 ∧
      u32List res.1 = whBlocks (pfx ++ ((sliceBytes data).drop off0.val).take (res.2.val - off0.val)) ⌝ ⦄ := by
  mvcgen -trivial [sha256.Sha256.update_loop, sha256.Sha256.update_loop.body]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => data.val.length - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => off0.val ≤ p.2.val ∧ p.2.val ≤ data.val.length ∧
      (p.2.val - off0.val) % 64 = 0 ∧
      u32List p.1 = whBlocks (pfx ++ ((sliceBytes data).drop off0.val).take (p.2.val - off0.val))
  case vc6.h_inv_init =>
    exact ⟨Nat.le_refl _, hoff0, by simp, by simpa using hst0⟩
  -- Close all arithmetic bounds / overflow / slice-range / copy-length side goals automatically
  all_goals try (
    first
    | (exfalso; rcases ‹↑off0 ≤ _ ∧ _› with ⟨_, _, _, _⟩
       have hmax : data.val.length ≤ Usize.max := data.property
       clear hst0 hpfx_mod hoff0; scalar_tac)
    | (rcases ‹↑off0 ≤ _ ∧ _› with ⟨_, _, _, _⟩
       clear hst0 hpfx_mod hoff0; scalar_tac))
  · -- loop body
    rename_i s hinv rem hrem _ hge blk hblk pair hpair i2 hi2 s1 hs1 s2 blk1 hs2 st1 hst1
    rcases hinv with ⟨ho_le, hle, hmod, hst⟩
    have hge' : 64 ≤ rem.val := by simpa [UScalar.le_equiv] using hge
    have hrem' : rem.val = data.val.length - s.2.val := by simpa [Slice.len_val] using hrem
    have hi2' : i2.val = s.2.val + 64 := by clear hst0 hpfx_mod hoff0; scalar_tac
    have hblk1_val : blk1.val = (data.val.drop s.2.val).take 64 := by
      have hback := hpair.2 s1 (by rw [hs1.2]; simp; omega)
      change (pair.2 s2).val = _
      rw [hs2, hback, hs1.1]
      have : i2.val - s.2.val = 64 := by omega
      rw [this]
    have hblk1_bytes : arrayBytes blk1 = ((sliceBytes data).drop s.2.val).take 64 := by
      simp [arrayBytes, sliceBytes, hblk1_val, List.map_take, List.map_drop]
    have htake_split :
        ((sliceBytes data).drop off0.val).take (i2.val - off0.val) =
        ((sliceBytes data).drop off0.val).take (s.2.val - off0.val) ++
          ((sliceBytes data).drop s.2.val).take 64 := by
      have hlen_d : (sliceBytes data).length = data.val.length := sliceBytes_length data
      have hadd : i2.val - off0.val = (s.2.val - off0.val) + 64 := by omega
      rw [hadd, List.take_add, List.drop_drop]
      have hsum : off0.val + (s.2.val - off0.val) = s.2.val := by omega
      rw [hsum]
    have hlen_cur : (pfx ++ ((sliceBytes data).drop off0.val).take (s.2.val - off0.val)).length % 64 = 0 := by
      rw [List.length_append, List.length_take, List.length_drop, sliceBytes_length]
      have : min (s.2.val - off0.val) (data.val.length - off0.val) = s.2.val - off0.val := by omega
      rw [this]; omega
    have hlen_blk : (((sliceBytes data).drop s.2.val).take 64).length = 64 := by
      rw [List.length_take, List.length_drop, sliceBytes_length]; omega
    refine ⟨⟨by simp; omega, by simp; omega, by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    dsimp only
    rw [hst1, hst, hblk1_bytes, ← whBlocks_append_block _ _ hlen_cur hlen_blk,
        List.append_assoc, ← htake_split]
  · -- loop exit
    rename_i s hinv rem hrem _ hlt
    rcases hinv with ⟨ho_le, hle, hmod, hst⟩
    have hlt' : rem.val < 64 := by
      by_contra hge
      exact hlt (by simpa [UScalar.le_equiv] using Nat.le_of_not_lt hge)
    have hrem' : rem.val = data.val.length - s.2.val := by simpa [Slice.len_val] using hrem
    simp only [PostCond.okAssertion]
    exact ⟨ho_le, hle, by omega, hmod, hst⟩

private def sha256_update_tail
    (st1 : Array Std.U32 8#usize) (buf1 : Array Std.U8 64#usize)
    (bl1 : Std.Usize) (tl1 : Std.U64) (data : Slice Std.U8) (off1 : Std.Usize) :
    RustM sha256.Sha256 := do
  let (a2, off2) ← sha256.Sha256.update_loop st1 data off1
  let i4 ← core.slice.Slice.len data
  let tail ← i4 - off2
  if tail > 0#usize
  then
    let (s, index_mut_back) ←
      core.Array.Insts.CoreOpsIndexIndexMut.index_mut
        (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice
        Std.U8)) buf1 { start := 0#usize, «end» := tail }
    let s1 ←
      core.Slice.Insts.CoreOpsIndexIndex.index
        (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice
        Std.U8) data { start := off2, «end» := i4 }
    let s2 ←
      core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s s1
    let a3 := index_mut_back s2
    ok ({ state := a2, buf := a3, buf_len := tail, total_len := tl1 } : sha256.Sha256)
  else ok ({ state := a2, buf := buf1, buf_len := bl1, total_len := tl1 } : sha256.Sha256)

private theorem sha256_update_tail_spec
    (st1 : Array Std.U32 8#usize) (buf1 : Array Std.U8 64#usize)
    (bl1 : Std.Usize) (tl1 : Std.U64) (data : Slice Std.U8) (off1 : Std.Usize)
    (absorbed : List Nat)
    (hbound : absorbed.length + data.val.length < 2 ^ 61)
    (htl1 : tl1.val = absorbed.length + data.val.length)
    (hoff1 : off1.val ≤ data.val.length)
    (hdisj : bl1.val = 0 ∨ off1.val = data.val.length)
    (hbl1 : bl1.val = (absorbed ++ (sliceBytes data).take off1.val).length % 64)
    (hbuf1 : (arrayBytes buf1).take bl1.val =
      (absorbed ++ (sliceBytes data).take off1.val).drop
        ((absorbed ++ (sliceBytes data).take off1.val).length - bl1.val))
    (hst1 : u32List st1 = whBlocks ((absorbed ++ (sliceBytes data).take off1.val).take
        ((absorbed ++ (sliceBytes data).take off1.val).length - bl1.val))) :
    ⦃ ⌜ True ⌝ ⦄
    sha256_update_tail st1 buf1 bl1 tl1 data off1
    ⦃ ⇓ h => ⌜ Sha256Inv h (absorbed ++ sliceBytes data) ⌝ ⦄ := by
  have hd_len : (sliceBytes data).length = data.val.length := sliceBytes_length data
  have hpfx1_len : ((absorbed ++ (sliceBytes data).take off1.val).take
      ((absorbed ++ (sliceBytes data).take off1.val).length - bl1.val)).length % 64 = 0 := by
    rw [List.length_take]; omega
  have hloop_spec := sha256_update_loop_spec st1 data off1
    ((absorbed ++ (sliceBytes data).take off1.val).take
      ((absorbed ++ (sliceBytes data).take off1.val).length - bl1.val))
    hoff1 hpfx1_len hst1
  mvcgen -trivial [sha256_update_tail, hloop_spec]
  -- Close all bounds / overflow / copy-length side goals automatically
  all_goals try (
    first
    | (simp; done)
    | (exfalso; rcases ‹↑off1 ≤ _ ∧ _› with ⟨_, _, _, _, _⟩
       clear hbuf1 hst1 hloop_spec hpfx1_len; scalar_tac)
    | (rcases ‹↑off1 ≤ _ ∧ _› with ⟨_, _, _, _, _⟩
       clear hbuf1 hst1 hloop_spec hpfx1_len; scalar_tac))
  · -- tail > 0 branch
    rename_i res hres tail htail _ hgt p hp s1 hs1 s2 a3 hs2
    rcases hres with ⟨ho_le, ho_end, hrem64, hmod64, hst2⟩
    have htail' : tail.val = data.val.length - res.2.val := by simpa [Slice.len_val] using htail
    have htail_pos : 0 < tail.val := by
      have : (0#usize).val < tail.val := by simpa [UScalar.lt_equiv] using hgt
      simpa using this
    have hbl1_zero : bl1.val = 0 := by
      rcases hdisj with h0' | hfull
      · exact h0'
      · omega
    have htake_full : (absorbed ++ (sliceBytes data).take off1.val).take
        ((absorbed ++ (sliceBytes data).take off1.val).length - bl1.val) =
        absorbed ++ (sliceBytes data).take off1.val := by
      rw [hbl1_zero, Nat.sub_zero, List.take_length]
    rw [htake_full] at hst2
    have hcomb : (absorbed ++ (sliceBytes data).take off1.val) ++
        ((sliceBytes data).drop off1.val).take (res.2.val - off1.val) =
        absorbed ++ (sliceBytes data).take res.2.val := by
      rw [List.append_assoc]
      congr 1
      have hadd : res.2.val = off1.val + (res.2.val - off1.val) := by omega
      conv_rhs => rw [hadd, List.take_add]
    rw [hcomb] at hst2
    have hlen_pfx_mod : (absorbed.length + res.2.val) % 64 = 0 := by
      have h1 : (absorbed.length + off1.val) % 64 = 0 := by
        have : (absorbed ++ (sliceBytes data).take off1.val).length = absorbed.length + off1.val := by
          rw [List.length_append, List.length_take, hd_len]; omega
        omega
      omega
    have htot_mod : (absorbed ++ sliceBytes data).length % 64 = tail.val := by
      rw [List.length_append, hd_len]; omega
    have htot_sub : (absorbed ++ sliceBytes data).length - tail.val = absorbed.length + res.2.val := by
      rw [List.length_append, hd_len]; omega
    have ha3_val : a3.val = s1.val ++ buf1.val.drop tail.val := by
      have hback := hp.2.2 s1 (by rw [hs1.2, Slice.len_val, htail']; simp)
      change (p.2 s2).val = _
      rw [hs2]
      rw [show (0#usize).val = 0 by decide, List.take_zero, List.nil_append] at hback
      exact hback
    refine ⟨by rw [List.length_append, hd_len]; exact hbound, htot_mod.symm, ?_, ?_, ?_⟩
    · rw [List.length_append, hd_len]; exact htl1
    · dsimp only
      rw [htot_sub]
      have hdrop_eq : (absorbed ++ sliceBytes data).drop (absorbed.length + res.2.val) =
          (sliceBytes data).drop res.2.val := by
        rw [List.drop_append]
        have h1 : absorbed.drop (absorbed.length + res.2.val) = [] :=
          List.drop_eq_nil_of_le (by omega)
        have h2 : absorbed.length + res.2.val - absorbed.length = res.2.val := by omega
        rw [h1, List.nil_append, h2]
      rw [hdrop_eq]
      unfold arrayBytes
      rw [ha3_val, List.map_append,
          List.take_append_of_le_length (by rw [List.length_map, hs1.2, Slice.len_val, Slice.length]; omega),
          List.take_of_length_le (by rw [List.length_map, hs1.2, Slice.len_val, Slice.length]; omega),
          hs1.1, Slice.len_val, Slice.length, sliceBytes, List.map_take, List.map_drop,
          List.take_of_length_le (by rw [List.length_drop, List.length_map])]
    · rw [htot_sub, hst2]
      congr 1
      rw [List.take_append]
      have h1 : absorbed.take (absorbed.length + res.2.val) = absorbed :=
        List.take_of_length_le (by omega)
      have h2 : absorbed.length + res.2.val - absorbed.length = res.2.val := by omega
      rw [h1, h2]
  · -- tail ≤ 0 branch
    rename_i res hres tail htail _ hngt
    rcases hres with ⟨ho_le, ho_end, hrem64, hmod64, hst2⟩
    have htail' : tail.val = data.val.length - res.2.val := by simpa [Slice.len_val] using htail
    have htail0 : tail.val = 0 := by
      by_contra hne
      exact hngt (by simpa [UScalar.lt_equiv] using Nat.pos_of_ne_zero hne)
    have hres_end : res.2.val = data.val.length := by omega
    rcases hdisj with hbl1_zero | hoff_end
    · have htake_full : (absorbed ++ (sliceBytes data).take off1.val).take
          ((absorbed ++ (sliceBytes data).take off1.val).length - bl1.val) =
          absorbed ++ (sliceBytes data).take off1.val := by
        rw [hbl1_zero, Nat.sub_zero, List.take_length]
      rw [htake_full] at hst2
      have hcomb : (absorbed ++ (sliceBytes data).take off1.val) ++
          ((sliceBytes data).drop off1.val).take (res.2.val - off1.val) =
          absorbed ++ sliceBytes data := by
        rw [List.append_assoc]
        congr 1
        have hadd : data.val.length = off1.val + (res.2.val - off1.val) := by omega
        conv_rhs => rw [← List.take_length (l := sliceBytes data), hd_len, hadd, List.take_add]
      rw [hcomb] at hst2
      have htot_mod : (absorbed ++ sliceBytes data).length % 64 = 0 := by
        have h1 : (absorbed.length + off1.val) % 64 = 0 := by
          have : (absorbed ++ (sliceBytes data).take off1.val).length = absorbed.length + off1.val := by
            rw [List.length_append, List.length_take, hd_len]; omega
          omega
        rw [List.length_append, hd_len]; omega
      refine ⟨by rw [List.length_append, hd_len]; exact hbound, ?_, ?_, ?_, ?_⟩
      · rw [hbl1_zero, htot_mod]
      · rw [List.length_append, hd_len]; exact htl1
      · rw [hbl1_zero, Nat.sub_zero, List.take_zero, List.drop_length]
      · rw [hbl1_zero, Nat.sub_zero, List.take_length]; exact hst2
    · have hres_eq : res.2.val = off1.val := by omega
      have htake_data : (sliceBytes data).take off1.val = sliceBytes data := by
        rw [hoff_end, ← hd_len, List.take_length]
      rw [htake_data] at hbl1 hbuf1 hst2
      rw [hres_eq, Nat.sub_self, List.take_zero, List.append_nil] at hst2
      refine ⟨by rw [List.length_append, hd_len]; exact hbound, hbl1, ?_, hbuf1, hst2⟩
      rw [List.length_append, hd_len]; exact htl1

/-- Theorem 8b: Fast chunked `Sha256::update` preserves `Sha256Inv`. -/
theorem sha256_update_spec (h0 : sha256.Sha256) (data : Slice Std.U8)
    (absorbed : List Nat) (hinv0 : Sha256Inv h0 absorbed)
    (hbound : absorbed.length + data.val.length < 2 ^ 61) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.update h0 data
    ⦃ ⇓ h => ⌜ Sha256Inv h (absorbed ++ sliceBytes data) ⌝ ⦄ := by
  rcases hinv0 with ⟨h61, hbl, htl, hbuf, hst⟩
  have hbl64 : h0.buf_len.val < 64 := by rw [hbl]; exact Nat.mod_lt _ (by decide)
  have hbuf_len64 : h0.buf.val.length = 64 := by simp [h0.buf.property]
  have hd_len : (sliceBytes data).length = data.val.length := sliceBytes_length data
  have hcast_d : (UScalar.cast .U64 data.len).val = data.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val]
    have h1 : data.val.length < 2 ^ 64 := by omega
    simpa [U64.size] using Nat.mod_eq_of_lt h1
  have hdecomp : sha256.Sha256.update h0 data = (do
      let i ← core.slice.Slice.len data
      let i1 ← lift (UScalar.cast .U64 i)
      let i2 ← core.num.U64.wrapping_add h0.total_len i1
      let (a, a1, i3, off) ←
        if h0.buf_len > 0#usize
        then
          do
          let rem ← 64#usize - h0.buf_len
          let take ← if i < rem then ok i else ok rem
          let i4 ← h0.buf_len + take
          let (s, index_mut_back) ←
            core.Array.Insts.CoreOpsIndexIndexMut.index_mut
              (core.Slice.Insts.CoreOpsIndexIndexMut
              (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice
              Std.U8)) h0.buf { start := h0.buf_len, «end» := i4 }
          let s1 ←
            core.Slice.Insts.CoreOpsIndexIndex.index
              (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice
              Std.U8) data { start := 0#usize, «end» := take }
          let s2 ←
            core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s s1
          let (a2, a3, i5) ←
            if i4 = 64#usize
            then
              do
              let a4 := index_mut_back s2
              let a5 ← sha256.compress_block h0.state a4
              ok (a5, a4, 0#usize)
            else let a4 := index_mut_back s2
                 ok (h0.state, a4, i4)
          ok (a2, a3, i5, take)
        else ok (h0.state, h0.buf, h0.buf_len, 0#usize)
      sha256_update_tail a a1 i3 i2 data off) := rfl
  rw [hdecomp]
  clear hdecomp
  have htail_spec := fun st1 buf1 bl1 tl1 off1 =>
    sha256_update_tail_spec st1 buf1 bl1 tl1 data off1 absorbed hbound
  mvcgen -trivial [htail_spec]
  -- Close all arithmetic bounds / overflow / slice-range / copy-length / impossible-branch side goals
  all_goals try (
    first
    | (simp; done)
    | (exfalso; clear hbuf hst htail_spec hcast_d; scalar_tac)
    | (clear hbuf hst htail_spec hcast_d; scalar_tac))
  -- Now only the semantic `htail_spec` preconditions on the 3 reachable branches remain!
  all_goals
    try (
      -- Branch 1: buf_len > 0, data < rem, i4 ≠ 64
      rename_i tl1 htl1 hpos rem hrem _ hlt i4 hi4 p hp s1 hs1 s2 hs2 hne64
      have hrem' : rem.val = 64 - h0.buf_len.val := by simpa using hrem
      have hlt' : data.val.length < rem.val := by simpa [UScalar.lt_equiv, Slice.len_val] using hlt
      have hi4' : i4.val = h0.buf_len.val + data.val.length := by
        clear hbuf hst htail_spec hcast_d; simpa [Slice.len_val] using hi4
      have htl1' : tl1.val = absorbed.length + data.val.length := by
        rw [htl1, htl, hcast_d]
        exact Nat.mod_eq_of_lt (by change absorbed.length + data.val.length < 2 ^ 64; omega)
      have htake_d : (sliceBytes data).take data.len.val = sliceBytes data := by
        rw [show data.len.val = (sliceBytes data).length by rw [Slice.len_val, Slice.length, hd_len],
            List.take_length]
      have hsub_new : (absorbed ++ sliceBytes data).length - i4.val = absorbed.length - h0.buf_len.val := by
        rw [List.length_append, hd_len]; omega
      first
      | exact htl1'
      | (rw [htake_d, hsub_new]
         have ha4_val : (p.2 s2).val = h0.buf.val.take h0.buf_len.val ++ data.val ++ h0.buf.val.drop i4.val := by
           have hback := hp.2.2 s1 (by rw [hs1.2, Slice.len_val]; simp; omega)
           rw [hs2, hback, hs1.1, show (0#usize).val = 0 by decide, Nat.sub_zero,
               List.drop_zero, show data.len.val = data.val.length from Slice.len_val data, List.take_length]
         rw [List.drop_append_of_le_length (by omega)]
         unfold arrayBytes
         rw [ha4_val, List.map_append, List.map_append]
         have hlen12 : ((h0.buf.val.take h0.buf_len.val).map (fun b => b.val) ++
             data.val.map (fun b => b.val)).length = i4.val := by
           simp [hbuf_len64]; omega
         rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), List.map_take]
         simpa [arrayBytes, sliceBytes] using congrArg (· ++ sliceBytes data) hbuf)
      | (rw [htake_d, hsub_new, List.take_append_of_le_length (by omega)]; exact hst))
  all_goals
    try (
      -- Branch 2: buf_len > 0, data ≥ rem, i4 = 64
      rename_i tl1 htl1 hpos rem hrem _ hge i4 hi4 p hp s1 hs1 s2 hs2 hi4_64 a4 st1 hst1
      have hrem' : rem.val = 64 - h0.buf_len.val := by simpa using hrem
      have hge' : rem.val ≤ data.val.length := by
        by_contra hlt; exact hge (by simpa [UScalar.lt_equiv, Slice.len_val] using Nat.lt_of_not_le hlt)
      have hi4' : i4.val = 64 := by simp [hi4_64]
      have htl1' : tl1.val = absorbed.length + data.val.length := by
        rw [htl1, htl, hcast_d]
        exact Nat.mod_eq_of_lt (by change absorbed.length + data.val.length < 2 ^ 64; omega)
      have hlen_cur : (absorbed ++ (sliceBytes data).take rem.val).length = absorbed.length + rem.val := by
        rw [List.length_append, List.length_take, hd_len]; omega
      first
      | exact htl1'
      | (simp [hlen_cur]; omega)
      | (have ha4_val : a4.val = h0.buf.val.take h0.buf_len.val ++ data.val.take rem.val := by
           have hback := hp.2.2 s1 (by rw [hs1.2]; simp; omega)
           change (p.2 s2).val = _
           rw [hs2, hback, hs1.1, show (0#usize).val = 0 by decide, Nat.sub_zero,
               List.drop_zero, hi4', List.drop_eq_nil_of_le (Nat.le_of_eq hbuf_len64), List.append_nil]
         have ha4_bytes : arrayBytes a4 =
             absorbed.drop (absorbed.length - h0.buf_len.val) ++ (sliceBytes data).take rem.val := by
           unfold arrayBytes
           rw [ha4_val, List.map_append, List.map_take, List.map_take]
           simpa [arrayBytes, sliceBytes] using congrArg (· ++ (sliceBytes data).take rem.val) hbuf
         have hpfx_mod : (absorbed.take (absorbed.length - h0.buf_len.val)).length % 64 = 0 := by
           rw [List.length_take]; omega
         have hblk_len : (absorbed.drop (absorbed.length - h0.buf_len.val) ++
             (sliceBytes data).take rem.val).length = 64 := by
           rw [List.length_append, List.length_drop, List.length_take, hd_len]; omega
         simp only [show (0#usize).val = 0 by decide, Nat.sub_zero, List.take_length]
         rw [hst1, hst, ha4_bytes, ← whBlocks_append_block _ _ hpfx_mod hblk_len]
         rw [← List.append_assoc, List.take_append_drop]))
  all_goals
    (
      -- Branch 3: buf_len = 0
      rename_i tl1 htl1 hnotpos
      have htl1' : tl1.val = absorbed.length + data.val.length := by
        rw [htl1, htl, hcast_d]
        exact Nat.mod_eq_of_lt (by change absorbed.length + data.val.length < 2 ^ 64; omega)
      first
      | exact htl1'
      | (simpa [show (0#usize).val = 0 by decide] using hbl)
      | (simpa [show (0#usize).val = 0 by decide] using hbuf)
      | (simpa [show (0#usize).val = 0 by decide] using hst))

/-! ## Part 3: `Sha256::finalize` equivalence to `WaystoneHash.digest` -/

private theorem zero_fill_loop_spec (loop_fn : Array Std.U8 64#usize → Std.Usize → RustM (Array Std.U8 64#usize))
    (limit : Std.Usize) (hlim : limit.val ≤ 64)
    (hdef : ∀ a i, loop_fn a i = loop (fun (a1, i1) =>
      if i1 < limit then do
        let a2 ← Array.update a1 i1 0#u8
        let i2 ← i1 + 1#usize
        ok (ControlFlow.cont (a2, i2))
      else ok (ControlFlow.done a1)) (a, i))
    (a0 : Array Std.U8 64#usize) (i0 : Std.Usize) (hi0 : i0.val ≤ limit.val) :
    ⦃ ⌜ True ⌝ ⦄
    loop_fn a0 i0
    ⦃ ⇓ a => ⌜ (arrayBytes a).take limit.val =
      (arrayBytes a0).take i0.val ++ List.replicate (limit.val - i0.val) 0 ⌝ ⦄ := by
  rw [hdef]
  mvcgen -trivial
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => limit.val - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => i0.val ≤ p.2.val ∧ p.2.val ≤ limit.val ∧
      (arrayBytes p.1).take p.2.val =
        (arrayBytes a0).take i0.val ++ List.replicate (p.2.val - i0.val) 0
  case vc6.h_inv_init =>
    exact ⟨Nat.le_refl _, hi0, by simp⟩
  all_goals try (clear hdef; rcases ‹_ ≤ _ ∧ _› with ⟨_, _, _⟩; scalar_tac)
  · rename_i s hinv hlt i1 hi1
    rcases hinv with ⟨hlo, hhi, htake⟩
    have hlt' : s.2.val < limit.val := by simpa [UScalar.lt_equiv] using hlt
    have hi1' : i1.val = s.2.val + 1 := by clear hdef htake; scalar_tac
    refine ⟨⟨by simp; omega, by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    dsimp only
    rw [hi1', arrayBytes_set_take s.1 s.2 0#u8 (by simp; omega), htake, List.append_assoc]
    have hrep : List.replicate (s.2.val - i0.val) 0 ++ [(0#u8).val] =
        List.replicate (s.2.val + 1 - i0.val) 0 := by
      have h1 : s.2.val + 1 - i0.val = (s.2.val - i0.val) + 1 := by omega
      rw [h1, List.replicate_succ']
      rfl
    rw [hrep]
  · rename_i s hinv hge
    rcases hinv with ⟨hlo, hhi, htake⟩
    have hge' : ¬ s.2.val < limit.val := by
      intro hlt; exact hge (by simpa [UScalar.lt_equiv] using hlt)
    have heq : s.2.val = limit.val := by omega
    simp only [PostCond.okAssertion]
    rw [← heq]; exact htake

@[spec]
theorem finalize_loop0_spec (a0 : Array Std.U8 64#usize) (i0 : Std.Usize) (hi0 : i0.val ≤ 64) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.finalize_loop0 a0 i0
    ⦃ ⇓ a => ⌜ arrayBytes a = (arrayBytes a0).take i0.val ++ List.replicate (64 - i0.val) 0 ⌝ ⦄ := by
  have h := zero_fill_loop_spec sha256.Sha256.finalize_loop0 64#usize (by decide)
    (fun _ _ => rfl) a0 i0 (by simpa using hi0)
  mvcgen -trivial [h]
  rename_i a
  intro ha
  simpa [List.take_of_length_le (by rw [arrayBytes_length]; decide : (arrayBytes a).length ≤ 64)] using ha

@[spec]
theorem finalize_loop1_spec (a0 : Array Std.U8 64#usize) (i0 : Std.Usize) (hi0 : i0.val ≤ 56) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.finalize_loop1 a0 i0
    ⦃ ⇓ a => ⌜ (arrayBytes a).take 56 = (arrayBytes a0).take i0.val ++ List.replicate (56 - i0.val) 0 ⌝ ⦄ := by
  have h := zero_fill_loop_spec sha256.Sha256.finalize_loop1 56#usize (by decide)
    (fun _ _ => rfl) a0 i0 (by simpa using hi0)
  simpa using h

@[spec]
theorem finalize_loop4_spec (a0 : Array Std.U8 64#usize) (i0 : Std.Usize) (hi0 : i0.val ≤ 56) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.finalize_loop4 a0 i0
    ⦃ ⇓ a => ⌜ (arrayBytes a).take 56 = (arrayBytes a0).take i0.val ++ List.replicate (56 - i0.val) 0 ⌝ ⦄ := by
  have h := zero_fill_loop_spec sha256.Sha256.finalize_loop4 56#usize (by decide)
    (fun _ _ => rfl) a0 i0 (by simpa using hi0)
  simpa using h

private theorem copy_len8_loop_spec
    (loop_fn : Array Std.U8 64#usize → Array Std.U8 8#usize → Std.Usize → RustM (Array Std.U8 64#usize))
    (hdef : ∀ a len_bytes i, loop_fn a len_bytes i = loop (fun (a1, i1) =>
      if i1 < 8#usize then do
        let b ← Array.index_usize len_bytes i1
        let idx ← 56#usize + i1
        let a2 ← Array.update a1 idx b
        let i2 ← i1 + 1#usize
        ok (ControlFlow.cont (a2, i2))
      else ok (ControlFlow.done a1)) (a, i))
    (a0 : Array Std.U8 64#usize) (len_bytes : Array Std.U8 8#usize) :
    ⦃ ⌜ True ⌝ ⦄
    loop_fn a0 len_bytes 0#usize
    ⦃ ⇓ a => ⌜ arrayBytes a = (arrayBytes a0).take 56 ++ arrayBytes len_bytes ⌝ ⦄ := by
  rw [hdef]
  mvcgen -trivial
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => 8 - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => p.2.val ≤ 8 ∧
      (arrayBytes p.1).take (56 + p.2.val) =
        (arrayBytes a0).take 56 ++ (arrayBytes len_bytes).take p.2.val
  case vc6.h_inv_init =>
    exact ⟨by simp, by simp⟩
  all_goals try (clear hdef; rcases ‹_ ≤ 8 ∧ _› with ⟨_, _⟩; scalar_tac)
  · rename_i s hinv hlt b hb idx hidx i1 hi1
    rcases hinv with ⟨h8, htake⟩
    have hlt' : s.2.val < 8 := by simpa [UScalar.lt_equiv] using hlt
    have hidx' : idx.val = 56 + s.2.val := by clear hdef htake; scalar_tac
    have hi1' : i1.val = s.2.val + 1 := by clear hdef htake; scalar_tac
    have hb_eq : b.val = (arrayBytes len_bytes)[s.2.val]'(by rw [arrayBytes_length]; simp; omega) := by
      rcases hb with ⟨_, h⟩; rw [arrayBytes_getElem _ _ (by simp; omega), h]
    refine ⟨⟨by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    dsimp only
    have hadd : 56 + i1.val = idx.val + 1 := by omega
    rw [hadd, arrayBytes_set_take s.1 idx b (by simp; omega), hidx', htake, List.append_assoc]
    rw [hi1', List.take_succ_eq_append_getElem (l := arrayBytes len_bytes) (i := s.2.val)
          (by rw [arrayBytes_length]; simp; omega), ← hb_eq]
  · rename_i s hinv hge
    rcases hinv with ⟨h8, htake⟩
    have hge' : ¬ s.2.val < 8 := by
      intro hlt; exact hge (by simpa [UScalar.lt_equiv] using hlt)
    have heq : s.2.val = 8 := by omega
    simp only [PostCond.okAssertion]
    rw [heq] at htake
    rw [show 56 + 8 = 64 by decide,
        List.take_of_length_le (l := arrayBytes s.1) (by rw [arrayBytes_length]; decide),
        List.take_of_length_le (l := arrayBytes len_bytes) (by rw [arrayBytes_length]; decide)] at htake
    exact htake

@[spec]
theorem finalize_loop2_spec (a0 : Array Std.U8 64#usize) (len_bytes : Array Std.U8 8#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.finalize_loop2 a0 len_bytes 0#usize
    ⦃ ⇓ a => ⌜ arrayBytes a = (arrayBytes a0).take 56 ++ arrayBytes len_bytes ⌝ ⦄ :=
  copy_len8_loop_spec sha256.Sha256.finalize_loop2 (fun _ _ _ => rfl) a0 len_bytes

@[spec]
theorem finalize_loop5_spec (a0 : Array Std.U8 64#usize) (len_bytes : Array Std.U8 8#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.finalize_loop5 a0 len_bytes 0#usize
    ⦃ ⇓ a => ⌜ arrayBytes a = (arrayBytes a0).take 56 ++ arrayBytes len_bytes ⌝ ⦄ :=
  copy_len8_loop_spec sha256.Sha256.finalize_loop5 (fun _ _ _ => rfl) a0 len_bytes

private theorem state_to_bytes_loop_spec
    (loop_fn : Array Std.U32 8#usize → Array Std.U8 32#usize → Std.Usize → RustM (Array Std.U8 32#usize))
    (hdef : ∀ st out j, loop_fn st out j = loop (fun (out1, j1) =>
      if j1 < 8#usize then do
        let w ← Array.index_usize st j1
        let word ← core.num.U32.to_be_bytes w
        let b0 ← Array.index_usize word 0#usize
        let base ← 4#usize * j1
        let out2 ← Array.update out1 base b0
        let b1 ← Array.index_usize word 1#usize
        let p1 ← base + 1#usize
        let out3 ← Array.update out2 p1 b1
        let b2 ← Array.index_usize word 2#usize
        let p2 ← base + 2#usize
        let out4 ← Array.update out3 p2 b2
        let b3 ← Array.index_usize word 3#usize
        let p3 ← base + 3#usize
        let out5 ← Array.update out4 p3 b3
        let j2 ← j1 + 1#usize
        ok (ControlFlow.cont (out5, j2))
      else ok (ControlFlow.done out1)) (out, j))
    (st : Array Std.U32 8#usize) (out0 : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄
    loop_fn st out0 0#usize
    ⦃ ⇓ out => ⌜ arrayBytes out =
      (u32List st).foldl (fun acc w => acc ++ waystoneBigEndian 4 w) [] ⌝ ⦄ := by
  rw [hdef]
  mvcgen -trivial [-Array.update_spec.mvcgen_spec, array_update_flat_spec]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => 8 - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => p.2.val ≤ 8 ∧
      (arrayBytes p.1).take (4 * p.2.val) =
        ((u32List st).take p.2.val).foldl (fun acc w => acc ++ waystoneBigEndian 4 w) []
  case vc6.h_inv_init =>
    exact ⟨by simp, by simp⟩
  all_goals try (
    first
    | (exfalso; clear hdef; rcases ‹_ ≤ 8 ∧ _› with ⟨_, _⟩; scalar_tac)
    | (clear hdef; rcases ‹_ ≤ 8 ∧ _› with ⟨_, _⟩; scalar_tac))
  · rename_i s hinv hlt w hw word hword
      b0 hb0 base hbase out2 hout2
      b1 hb1 p1 hp1 out3 hout3
      b2 hb2 p2 hp2 out4 hout4
      b3 hb3 p3 hp3 out5 hout5 j1 hj1
    rcases hinv with ⟨h8, htake⟩
    have hlt' : s.2.val < 8 := by simpa [UScalar.lt_equiv] using hlt
    have hbase' : base.val = 4 * s.2.val := by clear hdef htake; scalar_tac
    have hp1' : p1.val = 4 * s.2.val + 1 := by clear hdef htake; scalar_tac
    have hp2' : p2.val = 4 * s.2.val + 2 := by clear hdef htake; scalar_tac
    have hp3' : p3.val = 4 * s.2.val + 3 := by clear hdef htake; scalar_tac
    have hj1' : j1.val = s.2.val + 1 := by clear hdef htake; scalar_tac
    have hword_list : arrayBytes word = [b0.val, b1.val, b2.val, b3.val] := by
      have hb0' : b0 = word.val[0]'(by rw [word.property]; decide) := by rcases hb0 with ⟨_, h⟩; simpa using h
      have hb1' : b1 = word.val[1]'(by rw [word.property]; decide) := by rcases hb1 with ⟨_, h⟩; simpa using h
      have hb2' : b2 = word.val[2]'(by rw [word.property]; decide) := by rcases hb2 with ⟨_, h⟩; simpa using h
      have hb3' : b3 = word.val[3]'(by rw [word.property]; decide) := by rcases hb3 with ⟨_, h⟩; simpa using h
      apply List.ext_getElem
      · simp [arrayBytes_length]
      · intro k hk1 hk2
        simp only [List.length_cons, List.length_nil] at hk2
        rw [arrayBytes_getElem word k (by simp; omega)]
        match k with
        | 0 => simp [hb0']
        | 1 => simp [hb1']
        | 2 => simp [hb2']
        | 3 => simp [hb3']
        | k + 4 => omega
    have hw_eq : w.val = (u32List st)[s.2.val]'(by rw [u32List_length]; simp; omega) := by
      rcases hw with ⟨_, h⟩; rw [u32List_getElem _ _ (by simp; omega), h]
    have hstep1 : (arrayBytes out2).take (4 * s.2.val + 1) = (arrayBytes s.1).take (4 * s.2.val) ++ [b0.val] :=
      arrayBytes_set_val_take s.1 out2 (4 * s.2.val) b0 (by simp; omega) (by rw [← hbase']; exact hout2)
    have hstep2 : (arrayBytes out3).take (4 * s.2.val + 2) = (arrayBytes out2).take (4 * s.2.val + 1) ++ [b1.val] :=
      arrayBytes_set_val_take out2 out3 (4 * s.2.val + 1) b1 (by simp; omega) (by rw [← hp1']; exact hout3)
    have hstep3 : (arrayBytes out4).take (4 * s.2.val + 3) = (arrayBytes out3).take (4 * s.2.val + 2) ++ [b2.val] :=
      arrayBytes_set_val_take out3 out4 (4 * s.2.val + 2) b2 (by simp; omega) (by rw [← hp2']; exact hout4)
    have hstep4 : (arrayBytes out5).take (4 * s.2.val + 4) = (arrayBytes out4).take (4 * s.2.val + 3) ++ [b3.val] :=
      arrayBytes_set_val_take out4 out5 (4 * s.2.val + 3) b3 (by simp; omega) (by rw [← hp3']; exact hout5)
    refine ⟨⟨by simp; omega, ?_⟩, Or.inl (by simp; omega)⟩
    dsimp only
    rw [hj1', show 4 * (s.2.val + 1) = 4 * s.2.val + 4 by omega,
        hstep4, hstep3, hstep2, hstep1, htake,
        List.take_succ_eq_append_getElem (by rw [u32List_length]; simp; omega),
        List.foldl_append, List.foldl_cons, List.foldl_nil, ← hw_eq, ← hword, hword_list]
    simp [List.append_assoc]
  · rename_i s hinv hge
    rcases hinv with ⟨h8, htake⟩
    have hge' : ¬ s.2.val < 8 := by
      intro hlt; exact hge (by simpa [UScalar.lt_equiv] using hlt)
    have heq : s.2.val = 8 := by omega
    simp only [PostCond.okAssertion]
    rw [heq] at htake
    rw [List.take_of_length_le (by rw [arrayBytes_length]; decide),
        List.take_of_length_le (by rw [u32List_length]; decide)] at htake
    exact htake

@[spec]
theorem finalize_loop3_spec (st : Array Std.U32 8#usize) (out0 : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.finalize_loop3 st out0 0#usize
    ⦃ ⇓ out => ⌜ arrayBytes out =
      (u32List st).foldl (fun acc w => acc ++ waystoneBigEndian 4 w) [] ⌝ ⦄ :=
  state_to_bytes_loop_spec sha256.Sha256.finalize_loop3 (fun _ _ _ => rfl) st out0

@[spec]
theorem finalize_loop6_spec (st : Array Std.U32 8#usize) (out0 : Array Std.U8 32#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.finalize_loop6 st out0 0#usize
    ⦃ ⇓ out => ⌜ arrayBytes out =
      (u32List st).foldl (fun acc w => acc ++ waystoneBigEndian 4 w) [] ⌝ ⦄ :=
  state_to_bytes_loop_spec sha256.Sha256.finalize_loop6 (fun _ _ _ => rfl) st out0

/-- Theorem 8c: `Sha256::finalize` produces `WaystoneHash.digest absorbed`. -/
theorem sha256_finalize_spec (h : sha256.Sha256) (absorbed : List Nat)
    (hinv : Sha256Inv h absorbed) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.Sha256.finalize h
    ⦃ ⇓ out => ⌜ arrayBytes out = whDigest absorbed ⌝ ⦄ := by
  rcases hinv with ⟨h61, hbl, htl, hbuf, hst⟩
  have hbl64 : h.buf_len.val < 64 := by rw [hbl]; exact Nat.mod_lt _ (by decide)
  have hpfx_mod : (absorbed.take (absorbed.length - h.buf_len.val)).length % 64 = 0 := by
    rw [List.length_take]; omega
  mvcgen -trivial [sha256.Sha256.finalize,
    -Array.index_mut_usize_spec.mvcgen_spec, array_index_mut_usize_total]
  -- Close all bounds / overflow / loop-precondition side goals automatically
  all_goals try (
    first
    | decide
    | (exfalso; clear hbuf hst hpfx_mod; scalar_tac)
    | (clear hbuf hst hpfx_mod; scalar_tac))
  · -- > 56 branch: main postcondition
    rename_i bit_len hbit pair hpair i hi hgt a0 a1 ha1 a2 ha2 a3 ha3 len_b hlen_b a4 ha4 a5 ha5 out0 hout0 out
    intro hout
    have hi' : i.val = h.buf_len.val + 1 := by clear hbuf hst; scalar_tac
    have hgt' : 56 < i.val := by
      have : (56#usize).val < i.val := by simpa [UScalar.lt_equiv] using hgt
      simpa using this
    have hge56 : 56 ≤ absorbed.length % 64 := by omega
    have hbit' : bit_len.val = 8 * absorbed.length := by
      rw [hbit, htl, show (8#u64).val = 8 by decide, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by change 8 * absorbed.length < 2 ^ 64; omega)
    have hback : a0 = h.buf.set h.buf_len 128#u8 := by
      change pair.2 128#u8 = _; rw [hpair]
    have ha1_eq : arrayBytes a1 =
        absorbed.drop (absorbed.length - absorbed.length % 64) ++ [128] ++
          List.replicate (63 - absorbed.length % 64) 0 := by
      rw [ha1, hback, hi', arrayBytes_set_take h.buf h.buf_len 128#u8 (by simp; omega), hbuf, hbl]
      have hsub : 64 - (absorbed.length % 64 + 1) = 63 - absorbed.length % 64 := by omega
      rw [hsub]; rfl
    have ha4_eq : arrayBytes a4 = List.replicate 56 0 ++ waystoneBigEndian 8 (8 * absorbed.length) := by
      rw [ha4, ha3, hlen_b, hbit']; simp
    have hblk1_len : (arrayBytes a1).length = 64 := by simp [arrayBytes_length]
    have hblk2_len : (arrayBytes a4).length = 64 := by simp [arrayBytes_length]
    have hpfx1_mod : (absorbed.take (absorbed.length - absorbed.length % 64) ++ arrayBytes a1).length % 64 = 0 := by
      rw [List.length_append, hblk1_len, List.length_take]; omega
    rw [hout, whDigest_eq_foldl, whPad_split_ge56 absorbed hge56]
    rw [ha5, ha2, hst, hbl, ← whBlocks_append_block _ _ (by simpa [hbl] using hpfx_mod) hblk1_len,
        ← whBlocks_append_block _ _ hpfx1_mod hblk2_len, ha1_eq, ha4_eq]
  · -- ≤ 56 branch: main postcondition
    rename_i bit_len hbit pair hpair i hi hngt a0 a1 ha1 len_b hlen_b a2 ha2 a3 ha3 out0 hout0 out
    intro hout
    have hi' : i.val = h.buf_len.val + 1 := by clear hbuf hst; scalar_tac
    have hle56 : i.val ≤ 56 := by
      by_contra hgt; exact hngt (by simpa [UScalar.lt_equiv] using Nat.lt_of_not_le hgt)
    have hlt56 : absorbed.length % 64 < 56 := by omega
    have hbit' : bit_len.val = 8 * absorbed.length := by
      rw [hbit, htl, show (8#u64).val = 8 by decide, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by change 8 * absorbed.length < 2 ^ 64; omega)
    have hback : a0 = h.buf.set h.buf_len 128#u8 := by
      change pair.2 128#u8 = _; rw [hpair]
    have ha2_eq : arrayBytes a2 =
        absorbed.drop (absorbed.length - absorbed.length % 64) ++ [128] ++
          List.replicate (55 - absorbed.length % 64) 0 ++
          waystoneBigEndian 8 (8 * absorbed.length) := by
      rw [ha2, ha1, hback, hi', arrayBytes_set_take h.buf h.buf_len 128#u8 (by simp; omega),
          hbuf, hbl, hlen_b, hbit']
      have hsub : 56 - (absorbed.length % 64 + 1) = 55 - absorbed.length % 64 := by omega
      rw [hsub]; simp only [List.append_assoc]; rfl
    have hblk_len : (arrayBytes a2).length = 64 := by simp [arrayBytes_length]
    rw [hout, whDigest_eq_foldl, whPad_split_lt56 absorbed hlt56]
    rw [ha3, hst, hbl, ← whBlocks_append_block _ _ (by simpa [hbl] using hpfx_mod) hblk_len, ha2_eq]

/-! ## Part 4: `tagged_midstate`, `MIDSTATE_CHALLENGE`, and Theorem 8 (`challenge_spec`) -/

@[spec]
theorem tagged_midstate_loop_spec (digest : Array Std.U8 32#usize) (blk0 : Array Std.U8 64#usize) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.tagged_midstate_loop digest blk0 0#usize
    ⦃ ⇓ blk => ⌜ arrayBytes blk = arrayBytes digest ++ arrayBytes digest ⌝ ⦄ := by
  mvcgen -trivial [sha256.tagged_midstate_loop, sha256.tagged_midstate_loop.body,
    -Array.update_spec.mvcgen_spec, array_update_flat_spec]
  case vc1.γ => exact Nat
  case vc4.termination => exact fun p => 32 - p.2.val
  case vc3.rel => exact (· < ·)
  case vc5.hwf => exact wellFounded_lt
  case vc2.inv =>
    exact fun p => p.2.val ≤ 32 ∧
      (arrayBytes p.1).take p.2.val = (arrayBytes digest).take p.2.val ∧
      ((arrayBytes p.1).drop 32).take p.2.val = (arrayBytes digest).take p.2.val
  case vc6.h_inv_init =>
    exact ⟨by simp, by simp, by simp⟩
  all_goals try (
    first
    | (exfalso; rcases ‹_ ≤ 32 ∧ _› with ⟨_, _, _⟩; scalar_tac)
    | (rcases ‹_ ≤ 32 ∧ _› with ⟨_, _, _⟩; scalar_tac))
  · rename_i s hinv hlt b hb blk1 hblk1 idx2 hidx2 blk2 hblk2 i1 hi1
    rcases hinv with ⟨h32, ht1, ht2⟩
    have hlt' : s.2.val < 32 := by simpa [UScalar.lt_equiv] using hlt
    have hidx2' : idx2.val = 32 + s.2.val := by clear ht1 ht2; scalar_tac
    have hi1' : i1.val = s.2.val + 1 := by clear ht1 ht2; scalar_tac
    have hb_eq : b.val = (arrayBytes digest)[s.2.val]'(by rw [arrayBytes_length]; simp; omega) := by
      rcases hb with ⟨_, h⟩; rw [arrayBytes_getElem _ _ (by simp; omega), h]
    have h1 : (arrayBytes blk2).take (s.2.val + 1) = (arrayBytes digest).take (s.2.val + 1) := by
      have hpres : (arrayBytes blk2).take (s.2.val + 1) = (arrayBytes blk1).take (s.2.val + 1) := by
        apply List.ext_getElem
        · simp [arrayBytes_length]
        · intro k hk1 hk2
          have hk_lt : k < s.2.val + 1 := by simp [arrayBytes_length] at hk1; omega
          rw [List.getElem_take, List.getElem_take, arrayBytes_getElem _ k (by simp; omega),
              arrayBytes_getElem _ k (by simp; omega)]
          simp only [hblk2, hidx2']
          rw [List.getElem_set_ne (by omega)]
      rw [hpres, arrayBytes_set_val_take s.1 blk1 s.2.val b (by simp; omega) hblk1, ht1,
          List.take_succ_eq_append_getElem (l := arrayBytes digest) (i := s.2.val)
            (by rw [arrayBytes_length]; simp; omega), ← hb_eq]
    have h2 : ((arrayBytes blk2).drop 32).take (s.2.val + 1) = (arrayBytes digest).take (s.2.val + 1) := by
      apply List.ext_getElem
      · simp [arrayBytes_length]
      · intro k hk1 hk2
        have hk_lt : k < s.2.val + 1 := by simp [arrayBytes_length] at hk1; omega
        rw [List.getElem_take, List.getElem_drop, arrayBytes_getElem _ (32 + k) (by simp; omega),
            List.getElem_take, arrayBytes_getElem _ k (by simp; omega)]
        simp only [hblk2, hidx2']
        by_cases hks : k = s.2.val
        · subst hks
          rw [List.getElem_set_self]
          rcases hb with ⟨_, h⟩; rw [h]
        · rw [List.getElem_set_ne (by omega)]
          simp only [hblk1]
          rw [List.getElem_set_ne (by omega)]
          have hprev := congrArg (fun l => l[k]?) ht2
          simp only [List.getElem?_take_of_lt (by omega : k < s.2.val), List.getElem?_drop] at hprev
          rw [List.getElem?_eq_getElem (by rw [arrayBytes_length]; simp; omega),
              List.getElem?_eq_getElem (by rw [arrayBytes_length]; simp; omega),
              arrayBytes_getElem _ (32 + k) (by simp; omega),
              arrayBytes_getElem _ k (by simp; omega)] at hprev
          exact Option.some.inj hprev
    refine ⟨⟨by simp; omega, ?_, ?_⟩, Or.inl (by simp; omega)⟩
    · rw [hi1']; exact h1
    · rw [hi1']; exact h2
  · rename_i s hinv hge
    rcases hinv with ⟨h32, ht1, ht2⟩
    have hge' : ¬ s.2.val < 32 := by
      intro hlt; exact hge (by simpa [UScalar.lt_equiv] using hlt)
    have heq : s.2.val = 32 := by omega
    rw [heq, List.take_of_length_le (l := arrayBytes digest) (by rw [arrayBytes_length]; decide)] at ht1 ht2
    rw [List.take_of_length_le (l := (arrayBytes s.1).drop 32) (by rw [List.length_drop, arrayBytes_length]; decide)] at ht2
    simp only [PostCond.okAssertion]
    rw [← List.take_append_drop 32 (arrayBytes s.1), ht1, ht2]
    rfl

theorem tagged_midstate_spec (tag : Slice Std.U8) (htag : tag.val.length < 2 ^ 61) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.tagged_midstate tag
    ⦃ ⇓ st => ⌜ u32List st = whBlocks (whDigest (sliceBytes tag) ++ whDigest (sliceBytes tag)) ⌝ ⦄ := by
  have hu := fun h0 => sha256_update_const_spec h0 tag []
  have hf := fun h1 => sha256_finalize_spec h1 ([] ++ sliceBytes tag)
  unfold sha256.tagged_midstate
  mvcgen -trivial [sha256_new_spec, hu, hf, tagged_midstate_loop_spec, compress_block_spec]
  · assumption
  · simpa using htag
  · assumption
  · rename_i h0 hh0 h1 hh1 dig hdig blk0 _ blk1 hblk1 st
    intro hst
    have hdig' : arrayBytes dig = whDigest (sliceBytes tag) := by simpa using hdig
    have hblk1' : arrayBytes blk1 = whDigest (sliceBytes tag) ++ whDigest (sliceBytes tag) := by
      rw [hblk1, hdig']
    have hlen64 : (whDigest (sliceBytes tag) ++ whDigest (sliceBytes tag)).length = 64 := by
      rw [List.length_append, whDigest_length]
    rw [hst, whInitial_eq, hblk1', ← whBlocks_nil,
        ← whBlocks_append_block [] _ (by decide) hlen64, List.nil_append]

@[spec]
theorem midstate_challenge_spec :
    ⦃ ⌜ True ⌝ ⦄
    sha256.MIDSTATE_CHALLENGE
    ⦃ ⇓ st => ⌜ u32List st = whBlocks (whDigest waystoneTag ++ whDigest waystoneTag) ⌝ ⦄ := by
  unfold sha256.MIDSTATE_CHALLENGE
  mvcgen -trivial [core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
    tagged_midstate_spec]
  · simp [Array.to_slice, Array.make, Array.from_val]

/-- Theorem 8: `sha256::challenge` matches `WaystoneWire.challenge` instantiated with
    the concrete `WaystoneHash.digest` and `WaystoneWire.tag`. -/
@[spec]
theorem challenge_spec (r_bytes pk_bytes : Array Std.U8 66#usize) (msg : Slice Std.U8)
    (hmsg : msg.val.length + 196 < 2 ^ 61) :
    ⦃ ⌜ True ⌝ ⦄
    sha256.challenge r_bytes pk_bytes msg
    ⦃ ⇓ out => ⌜
      bytesToNat (arrayBytes out) =
        WaystoneWire.challenge id Nat.add Nat.mul List.append List.foldl
          whDigest waystoneTag (arrayBytes r_bytes) (arrayBytes pk_bytes) (sliceBytes msg) ⌝ ⦄ := by
  let pfx0 := whDigest waystoneTag ++ whDigest waystoneTag
  have ht_len : pfx0.length = 64 := by
    show (whDigest waystoneTag ++ whDigest waystoneTag).length = 64
    rw [List.length_append, whDigest_length]
  have hu1 := fun h => sha256_update_spec h (Array.to_slice r_bytes) pfx0
  have hu2 := fun h => sha256_update_spec h (Array.to_slice pk_bytes) (pfx0 ++ sliceBytes (Array.to_slice r_bytes))
  have hu3 := fun h => sha256_update_spec h msg ((pfx0 ++ sliceBytes (Array.to_slice r_bytes)) ++ sliceBytes (Array.to_slice pk_bytes))
  have hf := fun h => sha256_finalize_spec h (((pfx0 ++ sliceBytes (Array.to_slice r_bytes)) ++ sliceBytes (Array.to_slice pk_bytes)) ++ sliceBytes msg)
  unfold sha256.challenge
  mvcgen -trivial [core.array.Array.as_slice, rust_primitives.slice.array_as_slice,
    midstate_challenge_spec, sha256_from_midstate_spec, hu1, hu2, hu3, hf]
  · -- vc1: Sha256Inv after from_midstate
    rename_i st hst h hh
    exact sha256_inv_of_midstate h pfx0 ht_len (by rw [hh.1]; exact hst) hh.2.1 hh.2.2
  · -- vc2: length bound for update(r_bytes)
    simp [ht_len, Array.to_slice, r_bytes.property]
  · -- vc3: Sha256Inv after update(r_bytes)
    assumption
  · -- vc4: length bound for update(pk_bytes)
    simp [ht_len, Array.to_slice, sliceBytes_length, r_bytes.property, pk_bytes.property]
  · -- vc5: Sha256Inv after update(pk_bytes)
    assumption
  · -- vc6: length bound for update(msg)
    simp [ht_len, Array.to_slice, sliceBytes_length, r_bytes.property, pk_bytes.property]
    omega
  · -- vc7: final postcondition
    rename_i st hst h hh h1 hh1 h2 hh2 h3 hh3 out
    intro hout
    rw [hout]
    unfold WaystoneWire.challenge
    have hr_sl : sliceBytes (Array.to_slice r_bytes) = arrayBytes r_bytes := by
      simp [sliceBytes, arrayBytes, Array.to_slice]
    have hp_sl : sliceBytes (Array.to_slice pk_bytes) = arrayBytes pk_bytes := by
      simp [sliceBytes, arrayBytes, Array.to_slice]
    change bytesToNat (whDigest (((pfx0 ++ sliceBytes (Array.to_slice r_bytes)) ++
        sliceBytes (Array.to_slice pk_bytes)) ++ sliceBytes msg)) =
      bytesToNat (whDigest (pfx0 ++ ((arrayBytes r_bytes ++ arrayBytes pk_bytes) ++ sliceBytes msg)))
    rw [hr_sl, hp_sl]
    simp only [List.append_assoc]
  · -- vc8: Sha256Inv identity
    exact id

end Secp521r1LeanCheck.Verification
