import Drafts
import Rules

/- Model of Node::from_private and Node::from_public. The Rust key parsers
   are assumed to implement the pinned scalar and point predicates. -/
open P521 P521.Spec
namespace Wire.Envelope

abbrev Fields := UInt8 × Nat × Bytes × Nat × Bytes × Bytes

def kind (publicKey : Bool) : UInt8 := if publicKey then 1 else 0

def header (raw : Bytes) : Prop :=
  raw.size = 146 ∧ raw.extract 0 6 = text "P521" ++ #[version, 1]

def origin (raw : Bytes) : Prop :=
  raw[7]!.toNat ≠ 0 ∨ (raw.extract 8 12 = be 4 0 ∧ num (raw.extract 12 16) = 0)

instance (raw : Bytes) : Decidable (header raw) := by unfold header; infer_instance
instance (raw : Bytes) : Decidable (origin raw) := by unfold origin; infer_instance

def parse (publicKey : Bool) (raw : Bytes) : Option Fields := do
  guard (header raw ∧ raw[6]! = kind publicKey ∧ origin raw)
  let key := raw.extract 80 146
  if publicKey then
    let _ ← unpack key
  else
    guard (0 < num key ∧ num key < n)
  return (kind publicKey, raw[7]!.toNat, raw.extract 8 12,
          num (raw.extract 12 16), raw.extract 16 80, key)

-- The pinned oracle reads either kind. A typed import must accept precisely
-- its requested kind, with all five fields unchanged.
theorem typed_read (raw : Bytes) (publicKey : Bool) :
    parse publicKey raw = (readNode raw).filter (fun v => v.1 == kind publicKey) := by
  unfold readNode
  change _ = (do
    guard (header raw)
    guard (origin raw)
    let key := raw.extract 80 146
    if raw[6]! = 0 then
      guard (0 < num key ∧ num key < n)
    else
      guard (raw[6]! = 1)
      let _ ← unpack key
    pure (raw[6]!, raw[7]!.toNat, raw.extract 8 12, num (raw.extract 12 16),
          raw.extract 16 80, key) : Option Fields).filter _
  by_cases h : header raw
  · by_cases r : origin raw
    · by_cases z : raw[6]! = 0
      · by_cases sk : 0 < num (raw.extract 80 146) ∧ num (raw.extract 80 146) < n <;>
          cases publicKey <;> simp [parse, kind, guard, h, r, z, sk, Option.filter] <;> rfl
      · by_cases one : raw[6]! = 1
        · cases publicKey <;> cases u : unpack (raw.extract 80 146) <;>
            simp [parse, kind, guard, h, r, one, u, Option.filter] <;> rfl
        · cases publicKey <;> simp [parse, kind, guard, h, r, z, one] <;> rfl
    · simp [parse, guard, h, r] <;> rfl
  · simp [parse, guard, h] <;> rfl

-- A descriptor cannot reinterpret a private envelope as a public one.
theorem kind_separation (raw : Bytes) (accepted : (parse false raw).isSome) :
    parse true raw = none := by
  rw [typed_read] at accepted ⊢
  cases h : readNode raw with
  | none => simp [h, Option.filter] at accepted
  | some v =>
    by_cases priv : v.1 = 0
    · simp [kind, priv, Option.filter]
    · simp [h, kind, priv, Option.filter] at accepted

-- Only the chain may differ. This is parser acceptance, not a claim about
-- the children derived from the two distinct chain codes.
theorem chain_independent (a b : Bytes) (publicKey : Bool)
    (head : header a ↔ header b) (tag : a[6]! = b[6]!)
    (orig : origin a ↔ origin b) (key : a.extract 80 146 = b.extract 80 146) :
    (parse publicKey a).isSome = (parse publicKey b).isSome := by
  unfold parse
  simp only [head, tag, orig, key]
  cases publicKey <;> simp [Option.isSome_bind]

end Wire.Envelope
