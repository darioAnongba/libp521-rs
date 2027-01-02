/-!
The shared verifier uses the host's unbounded integer operations and
byte strings. The exporter preserves each literal as a natural number.
The first byte carries the point type, parity and high coordinate bit.
The signature puts the high bit of the response in the same byte.
-/
namespace WaystoneWire

variable {N B : Type} (lit : Nat → N)
variable (add mul div rem pow : N → N → N)
variable (empty : B) (byte : N → B) (cat : B → B → B)

-- Peel one low byte at a time and put the prefix first.
noncomputable def bigEndian (width : Nat) : N → B :=
  Nat.rec (motive := fun _ => N → B) (fun _ => empty)
    (fun _ prev x => cat (prev (div x (lit (nat_lit 256)))) (byte (rem x (lit (nat_lit 256))))) width

def splitAt := pow (lit (nat_lit 2)) (lit (nat_lit 520))

def pointHeader (x y : N) :=
  add (add (lit (nat_lit 8)) (mul (lit (nat_lit 2)) (rem y (lit (nat_lit 2)))))
    (div x (splitAt lit pow))

def scalarHeader (s : N) :=
  add (lit (nat_lit 16)) (mul (lit (nat_lit 4)) (div s (splitAt lit pow)))

noncomputable def low (x : N) :=
  bigEndian lit div rem empty byte cat (nat_lit 65) (rem x (splitAt lit pow))

noncomputable def point (x y : N) :=
  cat (byte (pointHeader lit add mul div rem pow x y))
    (low lit div rem pow empty byte cat x)

noncomputable def scalar (s : N) :=
  cat (byte (scalarHeader lit add mul div pow s))
    (low lit div rem pow empty byte cat s)

noncomputable def signature (x y s : N) :=
  let ph := pointHeader lit add mul div rem pow x y
  let sh := scalarHeader lit add mul div pow s
  cat (byte (add ph sh))
    (cat (low lit div rem pow empty byte cat x) (low lit div rem pow empty byte cat s))

-- Read the digest as an unsigned big-endian integer. Each prover
-- supplies a fold over its byte container.
variable (fold : (N → N → N) → N → B → N)

def readInt := fold (fun a b => add (mul a (lit (nat_lit 256))) b) (lit (nat_lit 0))

-- The hash sees the complete point encodings, in nonce then key order.
def challenge (digest : B → B) (tag r q msg : B) :=
  let t := digest tag
  readInt lit add mul fold (digest (cat (cat t t) (cat (cat r q) msg)))

-- Each hexadecimal digit below carries four bits. Group 15 digits at
-- a time so the importer's saved literals fit in an OCaml machine int.
def limb (hi : N) (lo : Nat) : N :=
  add (mul hi (lit (nat_lit 0x1000000000000000))) (lit lo)

def prime : N :=
  let next := limb lit add mul
  lit (nat_lit 0x00001ffffffffff)
   |> (next · (nat_lit 0xfffffffffffffff)) |> (next · (nat_lit 0xfffffffffffffff))
   |> (next · (nat_lit 0xfffffffffffffff)) |> (next · (nat_lit 0xfffffffffffffff))
   |> (next · (nat_lit 0xfffffffffffffff)) |> (next · (nat_lit 0xfffffffffffffff))
   |> (next · (nat_lit 0xfffffffffffffff)) |> (next · (nat_lit 0xfffffffffffffff))

def order : N :=
  let next := limb lit add mul
  lit (nat_lit 0x00001ffffffffff)
   |> (next · (nat_lit 0xfffffffffffffff)) |> (next · (nat_lit 0xfffffffffffffff))
   |> (next · (nat_lit 0xfffffffffffffff)) |> (next · (nat_lit 0xffffffffffa5186))
   |> (next · (nat_lit 0x8783bf2f966b7fc)) |> (next · (nat_lit 0xc0148f709a5d03b))
   |> (next · (nat_lit 0xb5c9b8899c47aeb)) |> (next · (nat_lit 0xb6fb71e91386409))

def coefficient : N :=
  let next := limb lit add mul
  lit (nat_lit 0x0000051953eb961)
   |> (next · (nat_lit 0x8e1c9a1f929a21a)) |> (next · (nat_lit 0x0b68540eea2da72))
   |> (next · (nat_lit 0x5b99b315f3b8b48)) |> (next · (nat_lit 0x9918ef109e15619))
   |> (next · (nat_lit 0x3951ec7e937b165)) |> (next · (nat_lit 0x2c0bd3bb1bf0735))
   |> (next · (nat_lit 0x73df883d2c34f1e)) |> (next · (nat_lit 0xf451fd46b503f00))

def gx : N :=
  let next := limb lit add mul
  lit (nat_lit 0x00000c6858e06b7)
   |> (next · (nat_lit 0x0404e9cd9e3ecb6)) |> (next · (nat_lit 0x62395b4429c6481))
   |> (next · (nat_lit 0x39053fb521f828a)) |> (next · (nat_lit 0xf606b4d3dbaa14b))
   |> (next · (nat_lit 0x5e77efe75928fe1)) |> (next · (nat_lit 0xdc127a2ffa8de33))
   |> (next · (nat_lit 0x48b3c1856a429bf)) |> (next · (nat_lit 0x97e7e31c2e5bd66))

def gy : N :=
  let next := limb lit add mul
  lit (nat_lit 0x000011839296a78)
   |> (next · (nat_lit 0x9a3bc0045c8a5fb)) |> (next · (nat_lit 0x42c7d1bd998f544))
   |> (next · (nat_lit 0x49579b446817afb)) |> (next · (nat_lit 0xd17273e662c97ee))
   |> (next · (nat_lit 0x72995ef42640c55)) |> (next · (nat_lit 0x0b9013fad076135))
   |> (next · (nat_lit 0x3c7086a272c2408)) |> (next · (nat_lit 0x8be94769fd16650))

def tagWord : N :=
  let next := limb lit add mul
  lit (nat_lit 0x000000736563703)
   |> (next · (nat_lit 0x5323172312d7363)) |> (next · (nat_lit 0x686e6f72722f636))
   |> (next · (nat_lit 0x8616c6c656e6765))

-- The tag is the ASCII string secp521r1-schnorr/challenge.
noncomputable def tag :=
  bigEndian lit div rem empty byte cat (nat_lit 27) (tagWord lit add mul)

-- A pair of canonical coordinates satisfies the curve equation iff
-- y² + 3x = x³ + b modulo p. This form also works for natural numbers.
def affine {T : Type} (both : T → T → T) (le lt eq : N → N → T) (x y : N) :=
  let p := prime lit add mul
  let b := coefficient lit add mul
  let reduced := fun v => both (le (lit (nat_lit 0)) v) (lt v p)
  both (reduced x) <| both (reduced y) <|
    eq (rem (add (mul y y) (mul (lit (nat_lit 3)) x)) p)
       (rem (add (mul (mul x x) x) b) p)

noncomputable def pointBytes {T : Type}
    (both : T → T → T) (someInt : (N → T) → T) (le lt eq : N → N → T)
    (eqBytes : B → B → T) (pk : B) : T :=
  someInt fun x => someInt fun y =>
    both (affine lit add mul rem both le lt eq x y)
      (eqBytes (point lit add mul div rem pow empty byte cat x y) pk)

-- Carry the same logical operations into each proof assistant. Both
-- instantiate T with Prop and the quantifiers with ordinary existence.
noncomputable def accepts {P T : Type}
    (both : T → T → T) (somePoint : (P → T) → T) (someInt : (N → T) → T)
    (eqBytes : B → B → T) (le lt : N → N → T)
    (finite : P → T) (x y : P → N) (g : P) (plus : P → P → P)
    (scale : N → P → P) (eqPoint : P → P → T)
    (digest : B → B) (pk msg sig : B) : T :=
  let enc := point lit add mul div rem pow empty byte cat
  let encSig := signature lit add mul div rem pow empty byte cat
  somePoint fun q => somePoint fun r => someInt fun s =>
    let cq := enc (x q) (y q)
    let cr := enc (x r) (y r)
    let e := challenge lit add mul cat fold digest (tag lit add mul div rem empty byte cat) cr cq msg
    both (finite q) <| both (finite r) <|
    both (le (lit (nat_lit 0)) s) <| both (lt s (order lit add mul)) <|
    both (eqBytes cq pk) <| both (eqBytes (encSig (x r) (y r) s) sig) <|
    eqPoint (scale s g) (plus r (scale e q))

end WaystoneWire
