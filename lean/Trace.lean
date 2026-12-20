import Products

/- The only trace inputs are synthetic, canonical raw residues.
   Output uses unsigned little-endian words and a separate sign bit. -/
open Packed521 Packed521.Scalar Packed521.Scalar.Montgomery
open Packed521.Scalar.Inversion

private def words (x : Nat) : String :=
  String.intercalate " " ((List.range 9).map fun i => toString ((x >>> (64*i)).toUInt64))

private def signed (v : Int) : String :=
  s!"{if v < 0 then 1 else 0} {words v.natAbs}"

private def product (name : String) (x y : Nat) : IO Unit := do
  let mut z := 0
  for i in [0:9] do
    let a := x / B^i % B
    let u := factor (z + a*y)
    let next := step z a y
    unless next == mulRow z a y do throw (IO.userError "product row disagrees")
    z := next
    IO.println s!"{name} {u} {z / radix} {words z}"
  unless correct z == decode (x*y) do throw (IO.userError "incorrect product")

private def retrieveTrace (x : Nat) : IO Unit := do
  let mut z := 0
  for i in [0:9] do
    let a := x / B^i % B
    let u := factor (z + a)
    let next := step z a 1
    unless next == exportRow z a 1 do throw (IO.userError "retrieval row disagrees")
    z := next
    IO.println s!"retrieve {u} {words z}"
  unless z == decode x do throw (IO.userError "incorrect retrieval")

private def inversionTrace (x : Nat) : IO Unit := do
  let mut s := start x
  for k in List.replicate (steps/62) 62 ++ [steps%62] do
    let a := jump {s with d := 1, e := 0} k
    let b := jump {s with d := 0, e := 1} k
    s := Products.execute s a b k
    let matrix := s!"{a.d} {b.d} {a.e} {b.e}"
    let state := s!"{signed s.f} {signed s.g} {signed s.d} {signed s.e}"
    IO.println s!"batch {k} {s.delta} {matrix} {state}"
  unless s.g == 0 do throw (IO.userError "incomplete batch schedule")
  match Products.finishWords x s with
  | none =>
    unless x == 0 do throw (IO.userError "nonzero inverse rejected")
    IO.println "none"
  | some y =>
    unless y < order && x*y % order == r2 do throw (IO.userError "incorrect inverse")
    IO.println s!"inverse {words y}"

def main : IO Unit := do
  let edges := [0, 1, order-1, encode 1, encode (order-1), inverse, r2, 2^520]
  let shifts := [0,1,2,3,25,26,27,61,62,63,123,124,125,519]
  -- Borrow chains just below, at and just above every limb boundary.
  let boundaries := (List.range 8).flatMap fun i =>
    let b := 2^(64*(i+1))
    [b-1, b, b+1]
  let inputs := edges ++ shifts.map (fun r => 3 * 2^r) ++ boundaries
  for x in inputs do
    let y := (x + r2) % order
    IO.println s!"case {words x} {words y}"
    product "import" x r2
    product "multiply" x y
    product "square" x x
    retrieveTrace x
    inversionTrace x
