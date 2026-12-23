import BinaryGain

/- Command line deliberately kept outside the proof modules. -/
open CNNA.PaperEExact

def horizon : Nat → TreeN
  | 0 => TreeN.zero
  | n+1 => TreeN.succ (horizon n)

def binary (n : Nat) : Signed :=
  ((List.range n.log2.succ).map (fun i => n.testBit i), [])

def main (args : List String) : IO Unit := do
  let pair := match args with
    | [] => some (20, 203)
    | [a, b] => do
      let n ← a.toNat?
      let g ← b.toNat?
      some (n, g)
    | _ => none
  let some (n, g) := pair
    | throw (IO.userError "Usage: lean --run io/Gain.lean [last-block normalized-gain]")
  let ok := certified (binary g) (horizon n)
  IO.println s!"last_block={n} normalized_gain={g} spaced={ok}"
