import Wire
import Compact

open P521 P521.Spec
namespace Wire

-- Signing serializes a canonical response and verifies the resulting
-- wire signature. Show that moving the self-check across the compact
-- codec preserves acceptance, including a failed equation.
theorem compact_check (pk msg full raw : Bytes) (ok : Compact.encode full = some raw) :
    Compact.verify shake pk msg raw = verify shake pk msg full := by
  simp [Compact.verify, (Compact.decode_encode ok).1]

-- Any verified expanded signature has exactly one accepted wire encoding.
theorem compact_release (pk msg full : Bytes) (ok : verify shake pk msg full = true) :
    ∃ raw, raw.size = 131 ∧ Compact.encode full = some raw ∧
      Compact.decode raw = some full ∧ Compact.verify shake pk msg raw = true ∧
      ∀ other, Compact.decode other = some full → other = raw := by
  obtain ⟨raw, size, back, valid, unique⟩ := Compact.complete shake pk msg full ok
  exact ⟨raw, size, (Compact.encode_decode back).1, back, valid, unique⟩

-- Confirm that the challenge used by signing and MuSig2 has the same
-- width and framing as the new upstream shortChallenge definition.
theorem short_shake (parts : List Bytes) :
    challenge shake parts = shortChallenge shake parts :=
  challenge_exact shake shake_width parts

end Wire
