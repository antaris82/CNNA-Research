import NativeDecimal
open NativeDecimal
/- every Unicode scalar value alone and between two digits; the expectation is plain arithmetic on the code point -/
def main : IO Unit := do
  let mut checks := 0
  let mut accepted := 0
  for i in List.range 0x110000 do
    if i < 0xD800 || 0xDFFF < i then
      let c := Char.ofNat i
      if c.toNat != i then throw (IO.userError s!"scalar {i}")
      let d := 48 ≤ i && i ≤ 57
      let want1 : Option Nat := if d then some (i-48) else none
      let want2 : Option Nat := if d then some (100+10*(i-48)+2) else if i == 95 then some 12 else none
      if decimalUtf8? (String.singleton c) != want1 then throw (IO.userError s!"alone {i}")
      if decimalUtf8? ("1" ++ String.singleton c ++ "2") != want2 then throw (IO.userError s!"embedded {i}")
      checks := checks+2
      if want1.isSome || want2.isSome then accepted := accepted+1
  IO.println s!"checks={checks} code points accepted in at least one position={accepted}"
