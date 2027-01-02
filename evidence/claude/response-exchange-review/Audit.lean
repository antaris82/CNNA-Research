import Lean
import DrainCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Resonant,`Fresh,`DrainCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Fresh.DrainCheck.rateAt
#print axioms CNNA.Fresh.DrainCheck.waiting
#print axioms CNNA.Fresh.DrainCheck.budget
#print axioms CNNA.Fresh.DrainCheck.twoEntries
#print axioms CNNA.Fresh.DrainCheck.keptMode
#print axioms CNNA.Fresh.DrainCheck.stepScale
#print axioms CNNA.Fresh.DrainCheck.outScale
#print axioms CNNA.Fresh.DrainCheck.drained
#print axioms CNNA.Fresh.DrainCheck.pairs
