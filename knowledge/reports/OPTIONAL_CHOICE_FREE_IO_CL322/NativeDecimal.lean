namespace NativeDecimal

def decimalBytes : List UInt8 → Nat → Bool → Option Nat
  | [], n, lastDigit => if lastDigit then some n else none
  | b :: bs, n, lastDigit =>
    let c := b.toNat
    if 48 ≤ c ∧ c ≤ 57 then decimalBytes bs (10*n+(c-48)) true
    else if c = 95 ∧ lastDigit = true then decimalBytes bs n false
    else none

def decimalUtf8? (s : String) : Option Nat :=
  decimalBytes s.toUTF8.data.toList 0 false

end NativeDecimal
