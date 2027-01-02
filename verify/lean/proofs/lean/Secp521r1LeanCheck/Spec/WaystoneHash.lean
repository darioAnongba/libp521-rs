/-!
SHA-256 over host words and byte strings. The loop traverses the half-open
interval from its first argument to its second one in ascending order.
The byte slice uses the same endpoint convention.
-/
namespace WaystoneHash

variable {N W B S : Type}
variable (lit : Nat → N) (plus sub mul div rem : N → N → N)
variable (word : N → W) (unsigned : W → N)
variable (add xor band bor : W → W → W) (inv : W → W) (shr shl : W → N → W)
variable (size : B → N) (empty : B) (cat : B → B → B) (replicate : N → N → B)
variable (extract : B → N → N → B) (num : B → N) (be : Nat → N → B)
variable (nil : S) (push : S → W → S) (get : S → N → W)
variable (tabulate : N → (N → W) → S) (zip : (W → W → W) → S → S → S)
variable (fold : (B → W → B) → B → S → B)
variable (loop : N → N → (S → N → S) → S → S)

def initial : S :=
  let next := fun v x => push v (word (lit x))
  nil
   |> (next · (nat_lit 0x6a09e667)) |> (next · (nat_lit 0xbb67ae85)) |> (next · (nat_lit 0x3c6ef372))
   |> (next · (nat_lit 0xa54ff53a)) |> (next · (nat_lit 0x510e527f)) |> (next · (nat_lit 0x9b05688c))
   |> (next · (nat_lit 0x1f83d9ab)) |> (next · (nat_lit 0x5be0cd19))

def constants : S :=
  let next := fun v x => push v (word (lit x))
  nil
   |> (next · (nat_lit 0x428a2f98)) |> (next · (nat_lit 0x71374491)) |> (next · (nat_lit 0xb5c0fbcf))
   |> (next · (nat_lit 0xe9b5dba5)) |> (next · (nat_lit 0x3956c25b)) |> (next · (nat_lit 0x59f111f1))
   |> (next · (nat_lit 0x923f82a4)) |> (next · (nat_lit 0xab1c5ed5)) |> (next · (nat_lit 0xd807aa98))
   |> (next · (nat_lit 0x12835b01)) |> (next · (nat_lit 0x243185be)) |> (next · (nat_lit 0x550c7dc3))
   |> (next · (nat_lit 0x72be5d74)) |> (next · (nat_lit 0x80deb1fe)) |> (next · (nat_lit 0x9bdc06a7))
   |> (next · (nat_lit 0xc19bf174)) |> (next · (nat_lit 0xe49b69c1)) |> (next · (nat_lit 0xefbe4786))
   |> (next · (nat_lit 0x0fc19dc6)) |> (next · (nat_lit 0x240ca1cc)) |> (next · (nat_lit 0x2de92c6f))
   |> (next · (nat_lit 0x4a7484aa)) |> (next · (nat_lit 0x5cb0a9dc)) |> (next · (nat_lit 0x76f988da))
   |> (next · (nat_lit 0x983e5152)) |> (next · (nat_lit 0xa831c66d)) |> (next · (nat_lit 0xb00327c8))
   |> (next · (nat_lit 0xbf597fc7)) |> (next · (nat_lit 0xc6e00bf3)) |> (next · (nat_lit 0xd5a79147))
   |> (next · (nat_lit 0x06ca6351)) |> (next · (nat_lit 0x14292967)) |> (next · (nat_lit 0x27b70a85))
   |> (next · (nat_lit 0x2e1b2138)) |> (next · (nat_lit 0x4d2c6dfc)) |> (next · (nat_lit 0x53380d13))
   |> (next · (nat_lit 0x650a7354)) |> (next · (nat_lit 0x766a0abb)) |> (next · (nat_lit 0x81c2c92e))
   |> (next · (nat_lit 0x92722c85)) |> (next · (nat_lit 0xa2bfe8a1)) |> (next · (nat_lit 0xa81a664b))
   |> (next · (nat_lit 0xc24b8b70)) |> (next · (nat_lit 0xc76c51a3)) |> (next · (nat_lit 0xd192e819))
   |> (next · (nat_lit 0xd6990624)) |> (next · (nat_lit 0xf40e3585)) |> (next · (nat_lit 0x106aa070))
   |> (next · (nat_lit 0x19a4c116)) |> (next · (nat_lit 0x1e376c08)) |> (next · (nat_lit 0x2748774c))
   |> (next · (nat_lit 0x34b0bcb5)) |> (next · (nat_lit 0x391c0cb3)) |> (next · (nat_lit 0x4ed8aa4a))
   |> (next · (nat_lit 0x5b9cca4f)) |> (next · (nat_lit 0x682e6ff3)) |> (next · (nat_lit 0x748f82ee))
   |> (next · (nat_lit 0x78a5636f)) |> (next · (nat_lit 0x84c87814)) |> (next · (nat_lit 0x8cc70208))
   |> (next · (nat_lit 0x90befffa)) |> (next · (nat_lit 0xa4506ceb)) |> (next · (nat_lit 0xbef9a3f7))
   |> (next · (nat_lit 0xc67178f2))

def rot (x : W) (n : Nat) : W :=
  bor (shr x (lit n)) (shl x (sub (lit (nat_lit 32)) (lit n)))

def extend (w : S) (i : N) : S :=
  let r := rot lit sub bor shr shl
  let back := fun n => get w (sub i (lit n))
  let x := back (nat_lit 15)
  let y := back (nat_lit 2)
  let s₀ := xor (xor (r x (nat_lit 7)) (r x (nat_lit 18))) (shr x (lit (nat_lit 3)))
  let s₁ := xor (xor (r y (nat_lit 17)) (r y (nat_lit 19))) (shr y (lit (nat_lit 10)))
  push w (add (add (add (back (nat_lit 16)) s₀) (back (nat_lit 7))) s₁)

def schedule (block : B) : S :=
  let seed := tabulate (lit (nat_lit 16)) fun i =>
    let off := mul (lit (nat_lit 4)) i
    word (num (extract block off (plus off (lit (nat_lit 4)))))
  loop (lit (nat_lit 16)) (lit (nat_lit 64))
    (extend lit sub add xor bor shr shl push get) seed

def round (k w v : S) (i : N) : S :=
  let r := rot lit sub bor shr shl
  let a := get v (lit (nat_lit 0))
  let b := get v (lit (nat_lit 1))
  let c := get v (lit (nat_lit 2))
  let d := get v (lit (nat_lit 3))
  let e := get v (lit (nat_lit 4))
  let f := get v (lit (nat_lit 5))
  let g := get v (lit (nat_lit 6))
  let h := get v (lit (nat_lit 7))
  let choose := xor (band e f) (band (inv e) g)
  let majority := xor (xor (band a b) (band b c)) (band c a)
  let s₁ := xor (xor (r e (nat_lit 6)) (r e (nat_lit 11))) (r e (nat_lit 25))
  let s₀ := xor (xor (r a (nat_lit 2)) (r a (nat_lit 13))) (r a (nat_lit 22))
  let t₁ := add (add (add (add h s₁) choose) (get k i)) (get w i)
  let t₂ := add s₀ majority
  let left := push (push (push (push nil (add t₁ t₂)) a) b) c
  push (push (push (push left (add d t₁)) e) f) g

def compress (state : S) (block : B) : S :=
  let w := schedule lit plus sub mul word add xor bor shr shl extract num push get tabulate loop block
  let k := constants lit word nil push
  let step := round lit sub add xor band bor inv shr shl nil push get k w
  zip add state (loop (lit (nat_lit 0)) (lit (nat_lit 64)) step state)

def pad (input : B) : B :=
  let width := lit (nat_lit 64)
  let zeros := rem (sub (lit (nat_lit 119)) (rem (size input) width)) width
  let start := cat input (replicate (lit (nat_lit 1)) (lit (nat_lit 128)))
  cat (cat start (replicate zeros (lit (nat_lit 0))))
    (be (nat_lit 8) (mul (lit (nat_lit 8)) (size input)))

def blocks (padded : B) : S :=
  let width := lit (nat_lit 64)
  let step := fun state i =>
    let off := mul width i
    compress lit plus sub mul word add xor band bor inv shr shl extract num nil push get
      tabulate zip loop state (extract padded off (plus off width))
  loop (lit (nat_lit 0)) (div (size padded) width) step (initial lit word nil push)

def digest (input : B) : B :=
  let padded := pad lit sub mul rem size cat replicate be input
  let state := blocks lit plus sub mul div word add xor band bor inv shr shl size extract num
    nil push get tabulate zip loop padded
  fold (fun out x => cat out (be (nat_lit 4) (unsigned x))) empty state

end WaystoneHash
