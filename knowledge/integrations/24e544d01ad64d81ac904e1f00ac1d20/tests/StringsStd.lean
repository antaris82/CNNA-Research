import NativeDecimal
-- separate runtime comparison with the standard parser; no theorem uses it
open NativeDecimal
def alphabet : List String := ["0", "9", "2", "_", "a", "+", "٤", " "]
def strings : Nat → List String
  | 0 => [""]
  | n+1 => (strings n).flatMap (fun x => alphabet.map (x ++ ·))
def shown (r : Option Nat) : String := match r with | some n => toString n | none => "none"
def codes (s : String) : String := ",".intercalate (s.toList.map (fun c => toString c.toNat))
def extra : List String := ["0","01_234","_4","4_","4__5","00000","1234567890123456789012345","４","𝟜","١","12\n","1_２"]
def main : IO Unit := do
  for k in List.range 6 do
    for s in strings k do if decimalUtf8? s != s.toNat? then throw (IO.userError s!"mismatch {codes s}")
  for s in extra do if decimalUtf8? s != s.toNat? then throw (IO.userError s!"mismatch {codes s}")
  IO.println "standard parser agrees on all listed strings"
