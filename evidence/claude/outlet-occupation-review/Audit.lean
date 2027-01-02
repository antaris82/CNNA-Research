import Lean
import GapCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Occupation,`GapCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Occupation.GapCheck.apartCancel
#print axioms CNNA.Occupation.GapCheck.resonance
#print axioms CNNA.Occupation.GapCheck.tickScale
#print axioms CNNA.Occupation.GapCheck.negLive
#print axioms CNNA.Occupation.GapCheck.zeroAt
#print axioms CNNA.Occupation.GapCheck.oneAt
#print axioms CNNA.Occupation.GapCheck.lightToRail
#print axioms CNNA.Occupation.GapCheck.inletToLight
#print axioms CNNA.Occupation.GapCheck.noGap
#print axioms CNNA.Occupation.GapCheck.rate
#print axioms CNNA.Occupation.GapCheck.rates
#print axioms CNNA.Occupation.GapCheck.noArrival
#print axioms CNNA.Occupation.GapCheck.levelSelf
#print axioms CNNA.Occupation.GapCheck.levelComm
#print axioms CNNA.Occupation.GapCheck.level_cert
#print axioms CNNA.Occupation.GapCheck.responseLevel
#print axioms CNNA.Occupation.GapCheck.threeLevels
#print axioms CNNA.Occupation.GapCheck.levelValues
#print axioms CNNA.Occupation.GapCheck.selection
