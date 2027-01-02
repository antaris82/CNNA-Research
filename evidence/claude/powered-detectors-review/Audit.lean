import Lean
import MirrorCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Powered,`MirrorCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Powered.distinct
#print axioms CNNA.Powered.gram
#print axioms CNNA.Powered.orth
#print axioms CNNA.Powered.off
#print axioms CNNA.Powered.flow
#print axioms CNNA.Powered.frame
#print axioms CNNA.Powered.readSpin
#print axioms CNNA.Powered.fixed
#print axioms CNNA.Powered.outside
#print axioms CNNA.Powered.older
#print axioms CNNA.Powered.photo
#print axioms CNNA.Powered.output
#print axioms CNNA.Powered.tap
#print axioms CNNA.Powered.capture
#print axioms CNNA.Powered.energyOne
#print axioms CNNA.Powered.energy
#print axioms CNNA.Powered.away
#print axioms CNNA.Powered.injectOne
#print axioms CNNA.Powered.supplyOne
#print axioms CNNA.Powered.incomingOne
#print axioms CNNA.Powered.outgoingOne
#print axioms CNNA.Powered.inject
#print axioms CNNA.Powered.supply
#print axioms CNNA.Powered.incoming
#print axioms CNNA.Powered.outgoing
#print axioms CNNA.Powered.leftInv
#print axioms CNNA.Powered.numerator
#print axioms CNNA.Powered.midpoint
#print axioms CNNA.Powered.skew
#print axioms CNNA.Powered.reduce
#print axioms CNNA.Powered.uniqueLaw
#print axioms CNNA.Powered.rescale
#print axioms CNNA.Powered.equalPower
#print axioms CNNA.Powered.balance
#print axioms CNNA.Powered.absorb
#print axioms CNNA.Powered.fire
#print axioms CNNA.Powered.debit
#print axioms CNNA.Powered.silent
#print axioms CNNA.Powered.unfunded
#print axioms CNNA.Powered.full
#print axioms CNNA.Powered.gain
#print axioms CNNA.Powered.cleared
#print axioms CNNA.Powered.stay
#print axioms CNNA.Powered.noEcho
#print axioms CNNA.Powered.passage
#print axioms CNNA.Powered.delay
#print axioms CNNA.Powered.separate
#print axioms CNNA.Powered.localPrep
#print axioms CNNA.Powered.both
#print axioms CNNA.Powered.double
#print axioms CNNA.Powered.isolated
#print axioms CNNA.Powered.equalArms
#print axioms CNNA.Powered.external
#print axioms CNNA.Powered.effectiveLaw
#print axioms CNNA.Powered.exampleGain
#print axioms CNNA.Powered.exhausted
#print axioms CNNA.Powered.exchange
#print axioms CNNA.Powered.generator
#print axioms CNNA.Powered.matched
#print axioms CNNA.MirrorCheck.sameStep
#print axioms CNNA.MirrorCheck.sameOrbit
#print axioms CNNA.MirrorCheck.noWinner
#print axioms CNNA.MirrorCheck.ends
#print axioms CNNA.MirrorCheck.rivalEnergy
#print axioms CNNA.MirrorCheck.rivalRead
#print axioms CNNA.MirrorCheck.rivalFixed
