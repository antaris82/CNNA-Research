import Lean
import LabCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Lab,`LabCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Lab.experiment
#print axioms CNNA.Lab.escape
#print axioms CNNA.Lab.comparison
#print axioms CNNA.LabCheck.sameReadings
#print axioms CNNA.LabCheck.swapIsometry
#print axioms CNNA.LabCheck.swapAmplitudes
#print axioms CNNA.LabCheck.twoReflections
