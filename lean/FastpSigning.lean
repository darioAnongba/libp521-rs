import FastpWallet

/- Draft 4. Work at the interface of the pinned point, SHAKE and scalar
   primitives. The machine routines, their timing, and the compiler are
   outside this model. Kani checks the masked byte reducer separately. -/
open P521 P521.Spec
namespace Fastp.Signing
set_option exponentiation.threshold 2048

def block (label : String) (parts : List Bytes) :=
  let buf := Wire.transcript shake 130 label parts
  (reduce (num (buf.extract 0 66)), buf.extract 66 130)

theorem block_exact (label : String) (parts : List Bytes) :
    block label parts = P521.Spec.split shake label parts := by
  simp only [block, Wire.transcript_exact, P521.Spec.split]
  rw [reduce_exact]
  generalize h : derive shake 130 label parts = bs
  have len : bs.size = 130 := by rw [← h]; exact Wire.shake_width _ _
  have bound := num_tail_bound (bs.extract 0 66).toList
  have size : (bs.extract 0 66).toList.length = 66 := by simp [len]
  rw [size, Array.toArray_toList] at bound
  exact bound

def root (seed : Bytes) : Option (Nat × Bytes) := do
  guard (32 ≤ seed.size ∧ seed.size ≤ 64)
  let out := block "hd/master" [seed]
  guard (out.1 ≠ 0)
  return out

theorem root_exact (seed : Bytes) : root seed = master shake seed := by
  simp only [root, block_exact, master]

def nextKey (parent : Nat × Bytes) (i : Nat) : Option (Nat × Bytes) := do
  guard (i < 2^32)
  let (t,c) := if i ≥ 2^31 then
      block "hd/hardened" [parent.2, be 66 parent.1, be 4 i]
    else
      Wallet.normal parent.2 (pack (base parent.1)) i
  let d := (parent.1 + t) % n
  guard (d ≠ 0)
  return (d,c)

theorem child_exact (parent : Nat × Bytes) (i : Nat) :
    nextKey parent i = privateChild shake parent i := by
  by_cases hard : i ≥ 2^31 <;>
    simp only [nextKey, hard, ite_true, ite_false, block_exact,
      Wallet.normal_exact, privateChild, child]

-- A failed step preserves the requested index. There is no automatic retry.
theorem path_exact (parent : Nat × Bytes) (path : List Nat) :
    walk nextKey parent path = walk (privateChild shake) parent path := by
  rw [show nextKey = privateChild shake from funext fun p => funext (child_exact p)]

theorem private_import (raw : Bytes) :
    Wire.Envelope.parse false raw = (readNode raw).filter (fun f => f.1 == 0) :=
  Wire.Envelope.typed_read raw false

def nonce (d : Nat) (pk m aux : Bytes) :=
  let mask := Wire.transcript shake 66 "schnorr/aux" [aux]
  let masked := (be 66 d).zipWith (· ^^^ ·) mask
  reduce (num (Wire.transcript shake 66 "schnorr/nonce" [masked, pk, m]))

theorem nonce_exact (d : Nat) (pk m aux : Bytes) :
    nonce d pk m aux = hash shake "schnorr/nonce"
      [(be 66 d).zipWith (· ^^^ ·) (derive shake 66 "schnorr/aux" [aux]), pk, m] := by
  simp only [nonce, Wire.transcript_exact, P521.Spec.hash]
  rw [reduce_exact]
  generalize h : derive shake 66 "schnorr/nonce" _ = bs
  have len : bs.size = 66 := by rw [← h]; exact Wire.shake_width _ _
  have bound := num_tail_bound bs.toList
  simpa [len, show 256^66 = 2^528 by decide] using bound

-- Model a Montgomery multiplication by x*y*inv modulo n. Given the
-- inverse-scale law, lifting e by RR and multiplying by d cancels both
-- divisions. This proof does not assume that e or the response is nonzero.
def mont (inv x y : Nat) := x*y*inv % n

theorem response_exact (r inv k e d : Nat) (scale : r*inv % n = 1) :
    (k + mont inv d (mont inv e (r*r % n))) % n = response k e d := by
  unfold mont response
  have remove (x y z : Nat) : x*(y % n)*z % n = x*y*z % n := by
    rw [← Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_mul_mod]
  rw [remove e, remove d]
  have reord : d*(e*(r*r)*inv)*inv = e*d*(r*inv)*(r*inv) := by ac_rfl
  rw [reord]
  have cancel (x : Nat) : x*(r*inv) % n = x % n := by
    rw [← Nat.mul_mod_mod, scale, Nat.mul_one]
  rw [cancel, cancel, Nat.add_mod_mod]

def candidate (d : Nat) (m aux : Bytes) :=
  let pk := pack (base d)
  let k := nonce d pk m aux
  let r := pack (base k)
  r ++ be 66 ((k + challenge r pk m * d) % n)

theorem candidate_exact (d : Nat) (m aux : Bytes) :
    candidate d m aux = schnorr shake d m aux := by
  simp only [candidate, nonce_exact, challenge_exact, schnorr, response]

-- Contract applies to the self-check too. The implementation evaluates
-- the public R+eP and the private sG separately, including infinity.
def sign (check : Check) (sk m aux : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  guard (nonce (num sk) pk m aux ≠ 0)
  let sig := candidate (num sk) m aux
  guard (verifyWith check pk m sig)
  return sig

theorem sign_exact (check : Check) (ok : Contract check) (sk m aux : Bytes) :
    sign check sk m aux = signChecked shake sk m aux := by
  simp only [sign, nonce_exact, candidate_exact, verify_exact check ok, signChecked]

end Fastp.Signing
