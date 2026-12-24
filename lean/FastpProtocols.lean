import FastpSigning
import Adaptor
import MuSigExtensions

/- Draft 4 functional models. Point operations, affine encodings and SHAKE
   have the meaning given by the pinned specification. The share and
   pre-signature equation checks are explicit backend assumptions below. -/
open P521 P521.Spec
namespace Fastp.Protocols
set_option exponentiation.threshold 2048

def draw (tag : String) (parts : List Bytes) :=
  reduce (num (Wire.transcript shake 66 tag parts))

theorem draw_exact (tag : String) (parts : List Bytes) :
    draw tag parts = hash shake tag parts := by
  rw [draw, Wire.transcript_exact, P521.Spec.hash, reduce_exact]
  generalize h : derive shake 66 tag parts = bs
  have len : bs.size = 66 := by rw [← h]; exact Wire.shake_width _ _
  have bound := num_tail_bound bs.toList
  simpa [len, show 256^66 = 2^528 by decide] using bound

def aggregate (keys : List Bytes) : Option Roster := do
  guard (2 ≤ keys.length ∧ keys.eraseDups = keys)
  let points ← keys.mapM decode
  let digest := Wire.transcript shake 64 "musig/list" [keys.foldl (· ++ ·) #[]]
  let weights := keys.zipIdx.map fun (key,i) =>
    if i = 1 then 1 else draw "musig/weight" [digest,key]
  guard (!weights.contains 0)
  let q := plus (List.zipWith times weights points)
  guard (q.z ≠ 0)
  return ⟨keys,weights,digest,pack q⟩

theorem aggregate_exact (keys : List Bytes) :
    aggregate keys = roster shake keys := by
  simp only [aggregate, roster, show decode = unpack from funext decode_exact,
    Wire.transcript_exact, draw_exact]

def early (d : Nat) (fresh : Bytes) : Option Reservation := do
  guard (0 < d ∧ d < n ∧ fresh.size = 32)
  let pk := pack (base d)
  let fields := [fresh,be 66 d,pk]
  let a := draw "musig/early/nonce1" fields
  let b := draw "musig/early/nonce2" fields
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨pk,a,b⟩

theorem early_exact (d : Nat) (fresh : Bytes) :
    early d fresh = reserve shake d fresh := by
  simp only [early, reserve, draw_exact]
  rfl

def beginSession (g : Roster) (i d : Nat) (m : Option Bytes) (fresh : Bytes) :
    Option Secrets := do
  guard (0 < d ∧ d < n ∧ fresh.size = 32)
  let key ← g.keys[i]?
  guard (pack (base d) = key)
  let parts := [fresh,be 66 d,key,g.digest,g.pk]
  let (a,b) := match m with
    | some msg => (draw "musig/nonce1" (parts ++ [msg]), draw "musig/nonce2" (parts ++ [msg]))
    | none => (draw "musig/pre/nonce1" parts, draw "musig/pre/nonce2" parts)
  guard (a ≠ 0 ∧ b ≠ 0)
  return ⟨a,b,pack (base a) ++ pack (base b),m,g,i⟩

theorem begin_exact (g : Roster) (i d : Nat) (m : Option Bytes) (fresh : Bytes) :
    beginSession g i d m fresh = start shake g i d m fresh := by
  cases m <;> simp only [beginSession, start, draw_exact] <;> rfl

def round (g : Roster) (m : Bytes) (raw : List Bytes) : Option Round := do
  guard (raw.length = g.keys.length ∧ raw.eraseDups = raw)
  let pairs ← raw.mapM fun pair => do
    guard (pair.size = 132)
    return (← decode (pair.extract 0 66), ← decode (pair.extract 66 132))
  let u := plus (pairs.map Prod.fst)
  let v := plus (pairs.map Prod.snd)
  guard (u.z ≠ 0 ∧ v.z ≠ 0)
  let b := draw "musig/binding" [pack u,pack v,g.pk,m]
  let r := plus [u,times b v]
  guard (r.z ≠ 0)
  return ⟨pairs,b,r,challenge (pack r) g.pk m⟩

theorem round_exact (g : Roster) (m : Bytes) (raw : List Bytes) :
    round g m raw = prepare shake g m raw := by
  simp only [round, prepare, decode_exact, draw_exact, challenge_exact]

-- The adapter reduces e*a before multiplying by d. The reference
-- multiplies e by a*d. Neither nonce binding nor challenge need be nonzero.
def localResponse (k₁ k₂ b e a d : Nat) :=
  ((k₁ + b*k₂)%n + (e*a%n)*d)%n

theorem local_exact (k₁ k₂ b e a d : Nat) :
    localResponse k₁ k₂ b e a d = response ((k₁ + b*k₂)%n) e (a*d) := by
  unfold localResponse response
  rw [← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mul_assoc]

abbrev ShareCheck := Roster → Round → Nat → Bytes → Option Nat

def partialResponse (check : ShareCheck) (state : Secrets) (d : Nat)
    (m : Bytes) (raw : List Bytes) : Option Bytes := do
  let i := state.position
  let g := state.group
  guard (state.message = none ∨ state.message = some m)
  guard (raw[i]? = some state.pair)
  guard (0 < d ∧ d < n ∧ g.keys[i]? = some (pack (base d)))
  let r ← round g m raw
  let a ← g.weights[i]?
  let out := be 66 (localResponse state.first state.second r.binding r.challenge a d)
  let _ ← check g r i out
  return out

theorem share_exact (check : ShareCheck) (ok : ∀ g r i raw, check g r i raw = checkShare g r i raw)
    (state : Secrets) (d : Nat) (m : Bytes) (pairs : List Bytes) :
    partialResponse check state d m pairs = share shake state d m pairs := by
  simp only [partialResponse, round_exact, local_exact, ok, share]

-- A failed attempt has the same terminal state as a successful one.
def consume (check : ShareCheck) (live : Option Secrets) (d : Nat) (m : Bytes)
    (pairs : List Bytes) : Option Secrets × Option Bytes :=
  (none, live.bind fun st => partialResponse check st d m pairs)

theorem consume_exact (check : ShareCheck) (ok : ∀ g r i raw, check g r i raw = checkShare g r i raw)
    (live : Option Secrets) (d : Nat) (m : Bytes) (pairs : List Bytes) :
    consume check live d m pairs = attempt shake live d m pairs := by
  simp only [consume, attempt, share_exact check ok]

theorem retry_fails (check : ShareCheck) (live : Option Secrets) (d : Nat)
    (m m' : Bytes) (pairs pairs' : List Bytes) :
    (consume check (consume check live d m pairs).1 d m' pairs').2 = none := by rfl

def total (xs : List Nat) := xs.foldl (fun acc s => (acc+s)%n) 0

theorem sum_exact (xs : List Nat) (a : Nat) :
    xs.foldl (fun acc s => (acc+s)%n) (a%n) = (a+xs.sum)%n := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, Nat.mod_add_mod, ih, List.sum_cons, Nat.add_assoc]

theorem total_exact (xs : List Nat) : total xs = xs.sum % n := by
  simpa [total] using sum_exact xs 0

theorem tweak_once (xs : List Nat) (e t : Nat) :
    (total xs + e*(t%n))%n = response (xs.sum%n) e t := by
  rw [total_exact, response, ← Nat.add_mod_mod, Nat.mul_mod_mod, Nat.add_mod_mod]

def finish (check : Check) (partialCheck : ShareCheck) (g : Roster) (m : Bytes)
    (pairs shares : List Bytes) (tweak : Nat) : Option Bytes := do
  guard (shares.length = g.keys.length)
  let r ← round g m pairs
  let parts ← shares.zipIdx.mapM fun (raw,i) => partialCheck g r i raw
  let sig := pack r.nonce ++ be 66 ((total parts + r.challenge*tweak)%n)
  guard (verifyWith check g.pk m sig)
  return sig

theorem combine_exact (check : Check) (ok : Contract check) (g : Roster) (m : Bytes)
    (pairs shares : List Bytes) :
    finish check checkShare g m pairs shares 0 = combine shake g m pairs shares := by
  simp only [finish, round_exact, Nat.mul_zero, Nat.add_zero, total_exact,
    Nat.mod_mod, verify_exact check ok, combine]

def preNonce (d : Nat) (pk tp m aux : Bytes) :=
  let mask := Wire.transcript shake 66 "schnorr/aux" [aux]
  let masked := (be 66 d).zipWith (· ^^^ ·) mask
  draw "schnorr/adaptor/nonce" [masked,pk,tp,m]

theorem pre_nonce_exact (d : Nat) (pk tp m aux : Bytes) :
    preNonce d pk tp m aux = adaptorNonce shake d pk tp m aux := by
  simp only [preNonce, adaptorNonce, Wire.transcript_exact, draw_exact]

abbrev PreCheck := Bytes → Bytes → Bytes → Bytes → Bool

def pre (check : PreCheck) (sk m aux tp : Bytes) : Option Bytes := do
  let pk ← publicX sk
  guard (aux.size = 32)
  let t ← decode tp
  let k := preNonce (num sk) pk tp m aux
  guard (k ≠ 0)
  let r := plus [base k,t]
  guard (r.z ≠ 0)
  let out := pack r ++ be 66 ((k + challenge (pack r) pk m * num sk)%n)
  guard (check pk m tp out)
  return out

theorem pre_exact (check : PreCheck) (ok : ∀ p m t v, check p m t v = preVerify shake p m t v)
    (sk m aux tp : Bytes) : pre check sk m aux tp = preSign shake sk m aux tp := by
  simp only [pre, decode_exact, pre_nonce_exact, challenge_exact, ok, preSign, response]
  rfl

-- The wallet additionally verifies the pre-signature before adapting.
def complete (check : Check) (pk m tp raw secret : Bytes) : Option Bytes := do
  guard (preVerify shake pk m tp raw)
  let pub ← publicX secret
  guard (pub = tp ∧ raw.extract 0 66 ≠ tp)
  let sig ← adapt raw secret
  guard (verifyWith check pk m sig)
  return sig

theorem complete_exact (check : Check) (ok : Contract check) (pk m tp raw secret : Bytes) :
    complete check pk m tp raw secret = (do
      guard (preVerify shake pk m tp raw)
      adaptChecked shake pk m tp raw secret) := by
  simp only [complete, verify_exact check ok, adaptChecked]

-- s + (n-1)*z is computed with the existing scalar multiply-add.
theorem extract_exact (s z : Nat) (hz : z < n) :
    (s + (n-1)*z)%n = (s+n-z)%n := by
  have hn : 0 < n := by decide
  have h : (s+(n-1)*z)+n = (s+n-z)+z*n := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm n z]
    have hle := Nat.mul_le_mul_left z hn
    omega
  calc
    _ = ((s+(n-1)*z)+n)%n := by simp
    _ = _ := by rw [h, Nat.add_mul_mod_self_right]

theorem round_trip (z t : Nat) (hz : z < n) (ht : t < n) :
    ((z+t)%n + (n-1)*z)%n = t := by
  rw [Nat.mod_add_mod, extract_exact _ _ hz]
  have h : z+t+n-z = t+n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

end Fastp.Protocols
