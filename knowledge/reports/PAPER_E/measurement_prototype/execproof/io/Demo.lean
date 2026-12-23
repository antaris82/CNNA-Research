import BinaryTrace

/- IO and block labels only. All comparison bits come from CNNA.PaperEExact. -/
open CNNA.PaperEExact

private def row (k : Nat) (m : Machine) : String :=
  let af := fullBit m false
  let ae := earlyBit m false
  let bf := fullBit m true
  let be := earlyBit m true
  s!"{k},{af},{ae},{af && !ae},{bf},{be},{bf && !be}"

private def rows : Nat → Nat → Machine → IO Unit
  | 0, _, _ => pure ()
  | n+1, k, m => do
    IO.println (row k m)
    rows n (k+1) (advance m)

def main (args : List String) : IO Unit := do
  let n := match args with
    | [] => 21
    | [s] => s.toNat?.getD 0
    | _ => 0
  if n == 0 then
    throw (IO.userError "Usage: lean --run io/Demo.lean [positive-number-of-blocks]")
  IO.println "k,A_full,A_early,A_late,B_full,B_early,B_late"
  rows n 0 start
