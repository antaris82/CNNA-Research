import Lean
import GroupingCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Phase,`GroupingCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Relative.move
#print axioms CNNA.Relative.orbit
#print axioms CNNA.Relative.conserved
#print axioms CNNA.Relative.labState
#print axioms CNNA.Relative.plain
#print axioms CNNA.Relative.law
#print axioms CNNA.Relative.source
#print axioms CNNA.Relative.pureTrain
#print axioms CNNA.Relative.empty
#print axioms CNNA.Relative.idleCell
#print axioms CNNA.Relative.blankOld
#print axioms CNNA.Relative.translate
#print axioms CNNA.Relative.pulses
#print axioms CNNA.Relative.equalStock
#print axioms CNNA.Relative.live
#print axioms CNNA.Relative.budget
#print axioms CNNA.Relative.retain
#print axioms CNNA.Relative.order
#print axioms CNNA.Relative.early
#print axioms CNNA.Relative.late
#print axioms CNNA.Relative.response
#print axioms CNNA.Relative.lifted
#print axioms CNNA.Relative.firstCase
#print axioms CNNA.Relative.secondCase
#print axioms CNNA.Relative.read
#print axioms CNNA.Relative.outcomes
#print axioms CNNA.Relative.intensity
#print axioms CNNA.Relative.wait
#print axioms CNNA.Relative.fade
#print axioms CNNA.Relative.delayLaw
#print axioms CNNA.Relative.history
#print axioms CNNA.Relative.contrast
#print axioms CNNA.Relative.funded
#print axioms CNNA.Relative.pos
#print axioms CNNA.Relative.twoPos
#print axioms CNNA.Relative.raw
#print axioms CNNA.Relative.signals
#print axioms CNNA.Relative.lateRaw
#print axioms CNNA.Relative.earlySign
#print axioms CNNA.Relative.reversal
#print axioms CNNA.GroupingCheck.pairStep
#print axioms CNNA.GroupingCheck.gapPair
#print axioms CNNA.GroupingCheck.split
#print axioms CNNA.GroupingCheck.stepLaw
#print axioms CNNA.GroupingCheck.balance
#print axioms CNNA.GroupingCheck.oneSlot
#print axioms CNNA.GroupingCheck.flips
#print axioms CNNA.GroupingCheck.bothInputs
#print axioms CNNA.GroupingCheck.recorded
