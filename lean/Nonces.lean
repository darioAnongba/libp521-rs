import Wire
import Adaptor
import MuSigExtensions

/- Nonce inputs are a protocol boundary. Compare the field lists,
   domains, rejection conditions and stored state with the executable
   spec. The digests themselves are not assumed to be collision-free. -/
open P521 P521.Spec

namespace Nonces

def draws (domain : String) (fields : List Bytes) :=
  (Wire.scalarDraw shake (domain ++ "1") fields,
   Wire.scalarDraw shake (domain ++ "2") fields)

def early (d : Nat) (fresh : Bytes) : Option Reservation := do
  guard (0 < d ∧ d < n ∧ fresh.size = 32)
  let pk := pack (base d)
  let (a,b) := draws "musig/early/nonce" [fresh, be 66 d, pk]
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨pk,a,b⟩

theorem early_exact (d : Nat) (fresh : Bytes) :
    early d fresh = reserve shake d fresh := by
  simp only [early, draws, Wire.hash_exact shake Wire.shake_width, reserve, earlyLabel]
  rfl

def forRoster (g : Roster) (i d : Nat) (msg : Option Bytes) (fresh : Bytes) :
    Option Secrets := do
  guard (0 < d ∧ d < n ∧ fresh.size = 32)
  let key ← g.keys[i]?
  guard (pack (base d) = key)
  let (a,b) := match msg with
    | none => draws "musig/pre/nonce" [fresh,be 66 d,key,g.digest,g.pk]
    | some m => draws "musig/nonce" [fresh,be 66 d,key,g.digest,g.pk,m]
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨a,b,pack (base a) ++ pack (base b),msg,g,i⟩

theorem roster_exact (g : Roster) (i d : Nat) (msg : Option Bytes) (fresh : Bytes) :
    forRoster g i d msg fresh = start shake g i d msg fresh := by
  cases msg <;>
    simp only [forRoster, draws, Wire.hash_exact shake Wire.shake_width, start] <;>
    rfl

-- Includes an absent slot. Even an invalid attempt leaves no nonce state.
theorem substituted (state : Secrets) (d : Nat) (msg : Bytes) (pairs : List Bytes)
    (bad : pairs[state.position]? ≠ some state.pair) :
    attempt shake (some state) d msg pairs = (none,none) := by
  by_cases bound : state.message = none ∨ state.message = some msg
  · simp [attempt, share, guard, bound, bad]
  · simp [attempt, share, guard, bound]

def adaptorDraw (d : Nat) (pk tp msg aux : Bytes) :=
  let mask := Wire.transcript shake 66 "schnorr/aux" [aux]
  let secret := (be 66 d).zipWith (· ^^^ ·) mask
  Wire.scalarDraw shake "schnorr/adaptor/nonce" [secret,pk,tp,msg]

theorem adaptor_exact (d : Nat) (pk tp msg aux : Bytes) :
    adaptorDraw d pk tp msg aux = adaptorNonce shake d pk tp msg aux := by
  simp only [adaptorDraw, Wire.transcript_exact, Wire.hash_exact shake Wire.shake_width,
    adaptorNonce]

end Nonces
