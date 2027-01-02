import Lean
import CountCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`CountCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Traces.CountCheck.byMouth
#print axioms CNNA.Traces.CountCheck.restore
#print axioms CNNA.Traces.CountCheck.lessMore
#print axioms CNNA.Traces.CountCheck.moreLess
#print axioms CNNA.Traces.CountCheck.pullPush
#print axioms CNNA.Traces.CountCheck.pushPull
#print axioms CNNA.Traces.CountCheck.countUndo
#print axioms CNNA.Traces.CountCheck.countRedo
#print axioms CNNA.Traces.CountCheck.tickAdd
#print axioms CNNA.Traces.CountCheck.countAgrees
#print axioms CNNA.Traces.CountCheck.countShift
#print axioms CNNA.Traces.CountCheck.passage
#print axioms CNNA.Traces.CountCheck.supportReverse
#print axioms CNNA.Traces.CountCheck.supportBack
#print axioms CNNA.Traces.CountCheck.alongSeparate
#print axioms CNNA.Traces.CountCheck.alongInverse
#print axioms CNNA.Traces.CountCheck.evolveInverse
