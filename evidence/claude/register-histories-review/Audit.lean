import Lean
import LayerCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Traces,`LayerCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Traces.LayerCheck.carried
#print axioms CNNA.Traces.LayerCheck.under
#print axioms CNNA.Traces.LayerCheck.distant
#print axioms CNNA.Traces.LayerCheck.apart
#print axioms CNNA.Traces.LayerCheck.modeInside
#print axioms CNNA.Traces.LayerCheck.silent
#print axioms CNNA.Traces.LayerCheck.untouched
#print axioms CNNA.Traces.LayerCheck.even
#print axioms CNNA.Traces.LayerCheck.supportTick
#print axioms CNNA.Traces.LayerCheck.supportWrite
#print axioms CNNA.Traces.LayerCheck.supportStep
#print axioms CNNA.Traces.LayerCheck.lowerCarry
#print axioms CNNA.Traces.LayerCheck.carryPair
#print axioms CNNA.Traces.LayerCheck.carryZero
#print axioms CNNA.Traces.LayerCheck.placed
#print axioms CNNA.Traces.LayerCheck.fetched
#print axioms CNNA.Traces.LayerCheck.raised
#print axioms CNNA.Traces.LayerCheck.strangers
#print axioms CNNA.Traces.LayerCheck.spread
#print axioms CNNA.Traces.LayerCheck.alone
#print axioms CNNA.Traces.LayerCheck.record
#print axioms CNNA.Traces.LayerCheck.separated
#print axioms CNNA.Traces.LayerCheck.recovered
#print axioms CNNA.Traces.LayerCheck.gramLayers
#print axioms CNNA.Traces.LayerCheck.evolveCombine
#print axioms CNNA.Traces.LayerCheck.seedWhole
#print axioms CNNA.Traces.LayerCheck.supportOrbit
#print axioms CNNA.Traces.LayerCheck.orbitWhole
#print axioms CNNA.Traces.LayerCheck.doubleEmpty
#print axioms CNNA.Traces.LayerCheck.regionalEnergy
#print axioms CNNA.Traces.LayerCheck.layerWeight
#print axioms CNNA.Traces.LayerCheck.wholeWeight
#print axioms CNNA.Traces.LayerCheck.balance
#print axioms CNNA.Traces.LayerCheck.labInside
#print axioms CNNA.Traces.LayerCheck.delayedInside
