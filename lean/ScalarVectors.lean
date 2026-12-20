import Inversion

open Packed521 Packed521.Scalar

private def emit (label : String) (x : Nat) : IO Unit := do
  let words := (List.range 9).map fun i => toString ((x >>> (64*i)).toUInt64)
  IO.println (String.intercalate " " (label :: words))

-- Raw Montgomery words, independently generated from the integer models.
def main : IO Unit := do
  let inputs := [("one",encode 1), ("last",encode (order-1)),
                 ("bit520",encode (2^520)), ("r2",r2), ("inverse",inverse)]
  emit "order" order
  for (label, x) in inputs do emit label x
  emit "negInv" negInv
  for (label, x) in inputs do
    let some y := Inversion.invert x | throw (IO.userError s!"inverse rejected {label}")
    unless x*y % order == r2 do throw (IO.userError s!"incorrect inverse for {label}")
    emit ("inv_" ++ label) y
