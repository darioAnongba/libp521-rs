import Secp521r1LeanCheck.Verification.WaystoneChallengeEquiv

set_option exponentiation.threshold 600
set_option linter.deprecated.syntax false

namespace Secp521r1LeanCheck.Verification

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open Std.Do WP RustM
open secp521r1_lean_check

/-!
# Top-level Verifier Decision Equivalence (`P521.Waystone.Refinement.concrete`)

Instantiates `WaystoneDecision.accepts` identically to `P521.Waystone.Refinement.concrete`
(from `Roasbeef/libp521@47c384f558`, `lean/WaystoneConcrete.lean` and
`lean/WaystoneIntegralGroup.lean`), proves Theorem 9 showing that the composed extracted
Rust verification pipeline (`typed_point_to_sec1`, `encode_point`, `decode_signature`,
and `challenge`, composed with a `CurveOracle` abstracting `src/fastp/`) accepts iff
`waystoneConcrete` holds, and runs an automated axiom audit over all Theorems 1–9.
-/

/-! ## Part 1: Exact `P521.Waystone.Refinement.concrete` instantiation -/

/-- Integral affine point representation matching `P521.Waystone.Integral.Raw`. -/
abbrev WgRaw := Option (ℤ × ℤ)

/-- Field division mod `p = 2^521 - 1` matching `P521.Waystone.Refinement.cdiv`. -/
noncomputable def wgCdiv (x y : ℤ) : ℤ :=
  x * (Int.pow y (waystonePrime - 2) % (waystonePrime : ℤ))

/-- Affine point constructor matching `P521.Waystone.Integral.aff`. -/
def wgAff (x y : ℤ) : WgRaw :=
  some (x % (waystonePrime : ℤ), y % (waystonePrime : ℤ))

/-- Point eliminator matching `P521.Waystone.Integral.view`. -/
def wgView (inf : WgRaw) (finite : ℤ → ℤ → WgRaw) : WgRaw → WgRaw
  | none => inf
  | some (x, y) => finite x y

/-- Field equality branch matching `P521.Waystone.Integral.ifEq`. -/
def wgIfEq (x y : ℤ) (yes no : WgRaw) : WgRaw :=
  if x % (waystonePrime : ℤ) = y % (waystonePrime : ℤ) then yes else no

/-- Natural-number iterator matching `P521.Waystone.Integral.iter`. -/
def wgIter (f : WgRaw → WgRaw) (z : WgRaw) (n : Nat) : WgRaw :=
  Nat.rec (motive := fun _ => WgRaw) z (fun _ a => f a) n

/-- Concrete group addition using `wgCdiv`. -/
noncomputable def wgAdd : WgRaw → WgRaw → WgRaw :=
  WaystoneGroup.add (fun n => ((id n : Nat) : ℤ)) (· - ·) (· * ·) wgCdiv
    none wgAff wgView wgIfEq

/-- Concrete scalar multiplication using `wgCdiv`. -/
noncomputable def wgScale : Nat → WgRaw → WgRaw :=
  WaystoneGroup.scale (fun n => ((id n : Nat) : ℤ)) (· - ·) (· * ·) wgCdiv
    none wgAff wgView wgIfEq wgIter

/-- Generator point `G` in `WgRaw`. -/
def wgG : WgRaw :=
  wgAff ((WaystoneWire.gx id Nat.add Nat.mul : Nat) : ℤ)
        ((WaystoneWire.gy id Nat.add Nat.mul : Nat) : ℤ)

/-- Canonical affine curve equation `0 ≤ x < p ∧ 0 ≤ y < p ∧ y² + 3x ≡ x³ + b (mod p)`. -/
def waystoneAffine (x y : Nat) : Prop :=
  WaystoneWire.affine id Nat.add Nat.mul Nat.mod And (· ≤ ·) (· < ·) Eq x y

/-- Exact concrete decision predicate matching `P521.Waystone.Refinement.concrete`
    (the predicate exported to Rocq to link Lean, Go, and C in `Roasbeef/libp521@47c384f558`). -/
noncomputable def waystoneConcrete : List Nat → List Nat → List Nat → Prop :=
  WaystoneDecision.accepts id Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.pow
    [] (fun x => [x]) List.append List.foldl And Exists (· ≤ ·) (· < ·) Eq Eq
    (Nat.cast : Nat → ℤ) (· - ·) (· * ·) wgCdiv none wgAff wgView
    wgIfEq wgIter Eq
    (· % (Nat.pow 2 32)) id (fun x y => (x + y) % (Nat.pow 2 32))
    (bits bne) (bits and) (bits or)
    (fun x => (Nat.pow 2 32) - 1 - x) (· >>> ·) (fun x n => (x <<< n) % (Nat.pow 2 32))
    List.length List.replicate (fun b i j => (b.drop i).take (j - i))
    [] (fun a x => a ++ [x]) listGet (fun n f => (List.range n).map f)
    List.zipWith List.foldl listLoop

lemma waystoneConcrete_iff (pk msg sig : List Nat) :
    waystoneConcrete pk msg sig ↔
      ∃ qx qy rx ry s,
        waystoneAffine qx qy ∧
        waystoneAffine rx ry ∧
        0 ≤ s ∧ s < waystoneOrder ∧
        waystonePoint qx qy = pk ∧
        waystoneSignature rx ry s = sig ∧
        wgScale s wgG =
          wgAdd (wgAff (rx : ℤ) (ry : ℤ))
            (wgScale (WaystoneWire.challenge id Nat.add Nat.mul List.append List.foldl
                whDigest waystoneTag (waystonePoint rx ry) pk msg)
              (wgAff (qx : ℤ) (qy : ℤ))) :=
  Iff.rfl

/-! ## Part 2: Injectivity of `waystonePoint` and `waystoneSignature` on canonical inputs -/

lemma waystonePoint_inj {x1 y1 x2 y2 : Nat}
    (hx1 : x1 < 2 ^ 521) (hx2 : x2 < 2 ^ 521)
    (heq : waystonePoint x1 y1 = waystonePoint x2 y2) :
    x1 = x2 ∧ y1 % 2 = y2 % 2 := by
  rw [waystonePoint_eq, waystonePoint_eq] at heq
  injection heq with hhdr hlow
  have h1 : x1 / 2 ^ 520 < 2 := div_pow520_lt_two hx1
  have h2 : x2 / 2 ^ 520 < 2 := div_pow520_lt_two hx2
  have hm1 : y1 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hm2 : y2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdiv : x1 / 2 ^ 520 = x2 / 2 ^ 520 := by omega
  have hpar : y1 % 2 = y2 % 2 := by omega
  have hmod : x1 % 2 ^ 520 = x2 % 2 ^ 520 := by
    rw [← bytesToNat_waystoneLow x1, ← bytesToNat_waystoneLow x2, hlow]
  have hx : x1 = x2 := by
    have e1 := Nat.div_add_mod x1 (2 ^ 520)
    have e2 := Nat.div_add_mod x2 (2 ^ 520)
    omega
  exact ⟨hx, hpar⟩

lemma waystoneSignature_inj {rx1 ry1 s1 rx2 ry2 s2 : Nat}
    (hrx1 : rx1 < 2 ^ 521) (hrx2 : rx2 < 2 ^ 521)
    (hs1 : s1 < 2 ^ 521) (hs2 : s2 < 2 ^ 521)
    (heq : waystoneSignature rx1 ry1 s1 = waystoneSignature rx2 ry2 s2) :
    rx1 = rx2 ∧ ry1 % 2 = ry2 % 2 ∧ s1 = s2 := by
  rw [waystoneSignature_eq, waystoneSignature_eq] at heq
  injection heq with hhdr htail
  have hlen1 : (waystoneLow rx1).length = (waystoneLow rx2).length := by
    rw [waystoneLow_length, waystoneLow_length]
  have ⟨hlow_r, hlow_s⟩ := List.append_inj htail hlen1
  have hr1 : rx1 / 2 ^ 520 < 2 := div_pow520_lt_two hrx1
  have hr2 : rx2 / 2 ^ 520 < 2 := div_pow520_lt_two hrx2
  have hs1' : s1 / 2 ^ 520 < 2 := div_pow520_lt_two hs1
  have hs2' : s2 / 2 ^ 520 < 2 := div_pow520_lt_two hs2
  have hm1 : ry1 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hm2 : ry2 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hdiv_r : rx1 / 2 ^ 520 = rx2 / 2 ^ 520 := by omega
  have hpar_r : ry1 % 2 = ry2 % 2 := by omega
  have hdiv_s : s1 / 2 ^ 520 = s2 / 2 ^ 520 := by omega
  have hmod_r : rx1 % 2 ^ 520 = rx2 % 2 ^ 520 := by
    rw [← bytesToNat_waystoneLow rx1, ← bytesToNat_waystoneLow rx2, hlow_r]
  have hmod_s : s1 % 2 ^ 520 = s2 % 2 ^ 520 := by
    rw [← bytesToNat_waystoneLow s1, ← bytesToNat_waystoneLow s2, hlow_s]
  have hrx : rx1 = rx2 := by
    have e1 := Nat.div_add_mod rx1 (2 ^ 520)
    have e2 := Nat.div_add_mod rx2 (2 ^ 520)
    omega
  have hs : s1 = s2 := by
    have e1 := Nat.div_add_mod s1 (2 ^ 520)
    have e2 := Nat.div_add_mod s2 (2 ^ 520)
    omega
  exact ⟨hrx, hpar_r, hs⟩

/-! ## Part 3: Curve arithmetic boundary (`src/fastp/`) and Theorem 9 -/

/-- Exact specification boundary for the two `src/fastp/` curve operations called during
    single-signature verification:
    - `decompress`: SEC 1 compressed 67-byte point decompression (`fastp::decompress_one`)
    - `verify_short`: short-challenge Schnorr curve equation check (`Context::verify_short`) -/
structure CurveOracle where
  decompress :
    Array Std.U8 67#usize → Option (Array Std.U8 66#usize × Array Std.U8 66#usize)
  verify_short :
    Array Std.U8 66#usize → Array Std.U8 66#usize →
    Array Std.U8 66#usize → Bool → Array Std.U8 66#usize → Array Std.U8 32#usize → Bool
  decompress_sound : ∀ sec qxA qyA,
    decompress sec = some (qxA, qyA) →
      let qx := bytesToNat (arrayBytes qxA)
      let qy := bytesToNat (arrayBytes qyA)
      waystoneAffine qx qy ∧
      arrayBytes sec = (2 + qy % 2) :: (qx / 2 ^ 520) :: waystoneLow qx
  decompress_complete : ∀ qx qy sec,
    waystoneAffine qx qy →
    arrayBytes sec = (2 + qy % 2) :: (qx / 2 ^ 520) :: waystoneLow qx →
      ∃ qxA qyA, decompress sec = some (qxA, qyA) ∧
        bytesToNat (arrayBytes qxA) = qx ∧
        bytesToNat (arrayBytes qyA) = qy
  verify_short_iff : ∀ qxA qyA rxA yOdd sA eA,
    let qx := bytesToNat (arrayBytes qxA)
    let qy := bytesToNat (arrayBytes qyA)
    let rx := bytesToNat (arrayBytes rxA)
    let s := bytesToNat (arrayBytes sA)
    let e := bytesToNat (arrayBytes eA)
    waystoneAffine qx qy →
    rx < waystonePrime →
    s < waystoneOrder →
    (verify_short qxA qyA rxA yOdd sA eA = true ↔
      ∃ ry, waystoneAffine rx ry ∧ (yOdd = true ↔ ry % 2 = 1) ∧
        wgScale s wgG = wgAdd (wgAff (rx : ℤ) (ry : ℤ)) (wgScale e (wgAff (qx : ℤ) (qy : ℤ))))

/-- Composed extracted Rust verification pipeline mirroring `PublicKey::from_bytes` +
    `Context::verify` (`typed_point_to_sec1` → `decompress` → `encode_point` →
    `decode_signature` → `challenge` → `verify_short`). -/
def rustVerifyPipeline (oracle : CurveOracle)
    (pk : Array Std.U8 66#usize) (msg : Slice Std.U8) (sig : Array Std.U8 131#usize) :
    RustM Bool := do
  let rpk ← wire.typed_point_to_sec1 pk
  match rpk with
  | core.result.Result.Err _ => ok false
  | core.result.Result.Ok sec =>
    match oracle.decompress sec with
    | none => ok false
    | some (qxA, qyA) =>
      let pk_enc ← wire.encode_point qxA qyA
      let rsig ← wire.decode_signature sig
      match rsig with
      | core.result.Result.Err _ => ok false
      | core.result.Result.Ok dec =>
        let e32 ← sha256.challenge dec.r_typed pk_enc msg
        ok (oracle.verify_short qxA qyA dec.x_r dec.y_r_odd dec.s_raw e32)

/-- Theorem 9: The composed extracted Rust verification pipeline accepts `(pk, msg, sig)`
    iff `waystoneConcrete (arrayBytes pk) (sliceBytes msg) (arrayBytes sig)` holds
    (modulo the `CurveOracle` boundary for `src/fastp/`). -/
theorem rustVerifyPipeline_spec (oracle : CurveOracle)
    (pk : Array Std.U8 66#usize) (msg : Slice Std.U8) (sig : Array Std.U8 131#usize)
    (hmsg : msg.val.length + 196 < 2 ^ 61) :
    ⦃ ⌜ True ⌝ ⦄
    rustVerifyPipeline oracle pk msg sig
    ⦃ ⇓ ok_flag => ⌜ ok_flag = true ↔
      waystoneConcrete (arrayBytes pk) (sliceBytes msg) (arrayBytes sig) ⌝ ⦄ := by
  unfold rustVerifyPipeline
  mvcgen -trivial [typed_point_to_sec1_spec, encode_point_spec, decode_signature_spec, challenge_spec]
  · -- vc1: Err from typed_point_to_sec1
    rename_i res e _ hres
    rcases hres with ⟨_, hno⟩
    constructor
    · intro hf; cases hf
    · intro hconc
      rw [waystoneConcrete_iff] at hconc
      rcases hconc with ⟨qx, qy, _, _, _, haff_q, _, _, _, hpk_eq, _, _⟩
      exact False.elim (hno ⟨qx, qy, haff_q.1.2, hpk_eq.symm⟩)
  · -- vc2: Ok sec from typed_point_to_sec1, none from decompress
    rename_i res sec _ hnone hres
    rcases hres with ⟨x, yBit, hx_lt, hyBit_lt, hpk_eq, hsec_eq⟩
    constructor
    · intro hf; cases hf
    · intro hconc
      rw [waystoneConcrete_iff] at hconc
      rcases hconc with ⟨qx, qy, _, _, _, haff_q, _, _, _, hpk_q, _, _⟩
      have hqx_lt : qx < waystonePrime := haff_q.1.2
      have hpt_eq : waystonePoint x yBit = waystonePoint qx qy := hpk_eq.symm.trans hpk_q.symm
      have ⟨hx_eq, hy_eq⟩ := waystonePoint_inj (lt_trans hx_lt waystonePrime_lt_pow521)
        (lt_trans hqx_lt waystonePrime_lt_pow521) hpt_eq
      have hyBit_eq : yBit = qy % 2 := by omega
      rw [hx_eq, hyBit_eq] at hsec_eq
      rcases oracle.decompress_complete qx qy sec haff_q hsec_eq with ⟨qxA, qyA, hsome, _, _⟩
      rw [hnone] at hsome
      cases hsome
  · -- vc3: encode_point precondition: bytesToNat (arrayBytes qxA) < 2^521
    rename_i _ sec _ qxA qyA hsome _
    have hsound := oracle.decompress_sound sec qxA qyA hsome
    exact lt_trans hsound.1.1.2 waystonePrime_lt_pow521
  · -- vc4: Err from decode_signature
    rename_i _ _ _ _ _ _ _ _ _ _ _ _ hdec
    constructor
    · intro hf; cases hf
    · intro hconc
      rw [waystoneConcrete_iff] at hconc
      rcases hconc with ⟨_, _, rx, ry, s, _, haff_r, _, hs_lt, _, hsig_eq, _⟩
      exact False.elim (hdec ⟨rx, ry, s, haff_r.1.2, hs_lt, hsig_eq.symm⟩)
  · -- vc5: challenge_spec length bound
    exact hmsg
  · -- vc6: Ok dec: main iff postcondition
    rename_i rpk sec _ qxA qyA hsome hrpk pk_enc hpk_enc rsig dec _ hrsig e32 he32
    rcases hrpk with ⟨x, yBit, hx_lt, hyBit_lt, hpk_eq, hsec_eq⟩
    have hsound := oracle.decompress_sound sec qxA qyA hsome
    rcases hsound with ⟨haff_q, hsec_q⟩
    have hqx_lt : bytesToNat (arrayBytes qxA) < waystonePrime := haff_q.1.2
    -- Prove pk_enc matches arrayBytes pk (and waystonePoint qx qy = arrayBytes pk)
    have hsec_match : (2 + yBit) :: (x / 2 ^ 520) :: waystoneLow x =
        (2 + bytesToNat (arrayBytes qyA) % 2) :: (bytesToNat (arrayBytes qxA) / 2 ^ 520) ::
          waystoneLow (bytesToNat (arrayBytes qxA)) := hsec_eq.symm.trans hsec_q
    injection hsec_match with h2y hrest
    injection hrest with hdiv_q hlow_q
    have hyBit_q : yBit = bytesToNat (arrayBytes qyA) % 2 := by omega
    have hpk_q : waystonePoint (bytesToNat (arrayBytes qxA)) (bytesToNat (arrayBytes qyA)) =
        arrayBytes pk := by
      rw [hpk_eq, waystonePoint_eq, waystonePoint_eq, hdiv_q, hlow_q, hyBit_q,
          Nat.mod_mod]
    have hpk_enc_eq : arrayBytes pk_enc = arrayBytes pk := hpk_enc.trans hpk_q
    -- Unpack decode_signature
    rcases hrsig with ⟨rx, yBitR, s, hrx_lt, hyBitR_lt, hs_lt, hsig_eq, hr_typed, hxr_val, hyodd_iff, hs_val⟩
    have hv_iff := oracle.verify_short_iff qxA qyA dec.x_r dec.y_r_odd dec.s_raw e32
      haff_q (by rw [hxr_val]; exact hrx_lt) (by rw [hs_val]; exact hs_lt)
    rw [hv_iff, waystoneConcrete_iff]
    constructor
    · -- Soundness: Rust pipeline accepts → waystoneConcrete holds
      rintro ⟨ry, haff_r, hry_odd, hgroup⟩
      rw [hxr_val] at haff_r hgroup
      rw [hs_val] at hgroup
      have hry_mod : ry % 2 = yBitR := by
        have hlt2 : ry % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h1 : ry % 2 = 1
        · have hy1 : yBitR = 1 := hyodd_iff.mp (hry_odd.mpr h1)
          omega
        · have hy0 : yBitR ≠ 1 := fun hy1 => h1 (hry_odd.mp (hyodd_iff.mpr hy1))
          omega
      have hr_pt : waystonePoint rx ry = arrayBytes dec.r_typed := by
        rw [hr_typed, waystonePoint_mod_two, hry_mod]
      have hsig_r : waystoneSignature rx ry s = arrayBytes sig := by
        rw [hsig_eq, waystoneSignature_mod_two, hry_mod]
      refine ⟨bytesToNat (arrayBytes qxA), bytesToNat (arrayBytes qyA), rx, ry, s,
        haff_q, haff_r, Nat.zero_le _, hs_lt, hpk_q, hsig_r, ?_⟩
      rw [hr_pt, ← hpk_enc_eq, ← he32]
      exact hgroup
    · -- Completeness: waystoneConcrete holds → Rust pipeline accepts
      rintro ⟨qx', qy', rx', ry', s', haff_q', haff_r', _, hs'_lt, hpk_q', hsig_r', hgroup'⟩
      -- Show (qx', qy') = (bytesToNat qxA, bytesToNat qyA) via decompress_complete
      have hpt_q_eq : waystonePoint x yBit = waystonePoint qx' qy' := hpk_eq.symm.trans hpk_q'.symm
      have ⟨hx_q', hy_q'⟩ := waystonePoint_inj (lt_trans hx_lt waystonePrime_lt_pow521)
        (lt_trans haff_q'.1.2 waystonePrime_lt_pow521) hpt_q_eq
      have hyBit_q' : yBit = qy' % 2 := by omega
      have hsec_q' : arrayBytes sec = (2 + qy' % 2) :: (qx' / 2 ^ 520) :: waystoneLow qx' := by
        rw [hsec_eq, hx_q', hyBit_q']
      rcases oracle.decompress_complete qx' qy' sec haff_q' hsec_q' with ⟨qxA', qyA', hsome', hqx'eq, hqy'eq⟩
      rw [hsome] at hsome'
      injection hsome' with hpair
      injection hpair with hqxa_eq hqya_eq
      have hqx_same : bytesToNat (arrayBytes qxA) = qx' := by rw [hqxa_eq, hqx'eq]
      have hqy_same : bytesToNat (arrayBytes qyA) = qy' := by rw [hqya_eq, hqy'eq]
      -- Show (rx', ry' % 2, s') = (rx, yBitR, s) via waystoneSignature_inj
      have hsig_both : waystoneSignature rx yBitR s = waystoneSignature rx' ry' s' :=
        hsig_eq.symm.trans hsig_r'.symm
      have ⟨hrx_same, hry_par, hs_same⟩ := waystoneSignature_inj
        (lt_trans hrx_lt waystonePrime_lt_pow521) (lt_trans haff_r'.1.2 waystonePrime_lt_pow521)
        (lt_trans hs_lt waystoneOrder_lt_pow521) (lt_trans hs'_lt waystoneOrder_lt_pow521)
        hsig_both
      have hry'_mod : ry' % 2 = yBitR := by
        have : yBitR % 2 = yBitR := Nat.mod_eq_of_lt hyBitR_lt
        omega
      have hr_pt' : waystonePoint rx' ry' = arrayBytes dec.r_typed := by
        rw [← hrx_same, hr_typed, waystonePoint_mod_two, hry'_mod]
      refine ⟨ry', ?_, ?_, ?_⟩
      · rw [hxr_val, hrx_same]; exact haff_r'
      · rw [hyodd_iff, hry'_mod]
      · rw [hs_val, hxr_val, hqx_same, hqy_same, hrx_same, hs_same, he32, ← hr_pt', hpk_enc_eq]
        exact hgroup'

end Secp521r1LeanCheck.Verification

/-! ## Automated Axiom Audit (Theorems 1–9) -/

open Lean Elab Command in
#eval (show CommandElabM Unit from do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``Secp521r1LeanCheck.Verification.canonical_field_spec,
    ``Secp521r1LeanCheck.Verification.canonical_scalar_spec,
    ``Secp521r1LeanCheck.Verification.valid_secret_spec,
    ``Secp521r1LeanCheck.Verification.encode_point_spec,
    ``Secp521r1LeanCheck.Verification.typed_point_to_sec1_spec,
    ``Secp521r1LeanCheck.Verification.encode_sec1_spec,
    ``Secp521r1LeanCheck.Verification.validate_sec1_header_spec,
    ``Secp521r1LeanCheck.Verification.encode_secret_spec,
    ``Secp521r1LeanCheck.Verification.decode_secret_spec,
    ``Secp521r1LeanCheck.Verification.encode_signature_spec,
    ``Secp521r1LeanCheck.Verification.decode_signature_spec,
    ``Secp521r1LeanCheck.Verification.compress_block_spec,
    ``Secp521r1LeanCheck.Verification.sha256_new_spec,
    ``Secp521r1LeanCheck.Verification.sha256_from_midstate_spec,
    ``Secp521r1LeanCheck.Verification.sha256_update_const_spec,
    ``Secp521r1LeanCheck.Verification.sha256_update_spec,
    ``Secp521r1LeanCheck.Verification.sha256_finalize_spec,
    ``Secp521r1LeanCheck.Verification.tagged_midstate_spec,
    ``Secp521r1LeanCheck.Verification.midstate_challenge_spec,
    ``Secp521r1LeanCheck.Verification.challenge_spec,
    ``Secp521r1LeanCheck.Verification.rustVerifyPipeline_spec
  ]
  targets.forM fun thm => do
    let deps ← liftCoreM (collectAxioms thm)
    let extra := deps.filter fun ax => !(allowed.contains ax)
    unless extra.isEmpty do
      throwError "Axiom audit failed: {thm} uses unexpected axioms {extra}")
