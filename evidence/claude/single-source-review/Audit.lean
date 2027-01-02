import Lean
import QuantumCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Source,`QuantumCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Source.energyOne
#print axioms CNNA.Source.remote
#print axioms CNNA.Source.injectOne
#print axioms CNNA.Source.supplyOne
#print axioms CNNA.Source.incomingOne
#print axioms CNNA.Source.outgoingOne
#print axioms CNNA.Source.absorption
#print axioms CNNA.Source.readout
#print axioms CNNA.Source.feed
#print axioms CNNA.Source.exitRail
#print axioms CNNA.Source.portFrame
#print axioms CNNA.Source.scatter
#print axioms CNNA.Source.untouched
#print axioms CNNA.Source.mouth
#print axioms CNNA.Source.conservation
#print axioms CNNA.Source.material
#print axioms CNNA.Source.power
#print axioms CNNA.Source.cable
#print axioms CNNA.Source.paths
#print axioms CNNA.Source.upstream
#print axioms CNNA.Source.positive
#print axioms CNNA.Source.unity
#print axioms CNNA.Source.twice
#print axioms CNNA.Source.transverse
#print axioms CNNA.Source.direct
#print axioms CNNA.Source.fromEmpty
#print axioms CNNA.Source.still
#print axioms CNNA.Source.charge
#print axioms CNNA.Source.waitStep
#print axioms CNNA.Source.ledger
#print axioms CNNA.Source.fires
#print axioms CNNA.Source.prep
#print axioms CNNA.Source.detect
#print axioms CNNA.Source.splitEnergy
#print axioms CNNA.Source.twoSites
#print axioms CNNA.Source.obstruction
#print axioms CNNA.Source.working
#print axioms CNNA.Source.branching
#print axioms CNNA.Source.oneSource
#print axioms CNNA.Source.necessary
#print axioms CNNA.Source.requiresLight
#print axioms CNNA.Source.gone
#print axioms CNNA.Source.after
#print axioms CNNA.Source.late
#print axioms CNNA.Source.window
#print axioms CNNA.Source.onlyTime
#print axioms CNNA.Source.oneIf
#print axioms CNNA.Source.dichotomy
#print axioms CNNA.Source.classification
#print axioms CNNA.Source.darkPort
#print axioms CNNA.Source.independent
#print axioms CNNA.Source.noRemote
#print axioms CNNA.Source.initialEnergy
#print axioms CNNA.Source.noLight
#print axioms CNNA.Source.fullBalance
#print axioms CNNA.QuantumCheck.sq
#print axioms CNNA.QuantumCheck.shares
#print axioms CNNA.QuantumCheck.shares'
#print axioms CNNA.QuantumCheck.localBound
#print axioms CNNA.QuantumCheck.wholeQuantum
#print axioms CNNA.QuantumCheck.atMostOne
#print axioms CNNA.QuantumCheck.evenNone
