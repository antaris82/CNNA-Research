import NativeDecimal

namespace NativeDecimal

def blocksWith {α : Type} (parse : α → Option Nat) : List α → Nat
  | [] => 21
  | [s] => (parse s).getD 0
  | _ => 0

def pairWith {α : Type} (parse : α → Option Nat) : List α → Option (Nat × Nat)
  | [] => some (20, 203)
  | [a, b] => do
    let n ← parse a
    let g ← parse b
    some (n, g)
  | _ => none

def demoBlocks := blocksWith decimalUtf8?
def gainPair := pairWith decimalUtf8?

end NativeDecimal
