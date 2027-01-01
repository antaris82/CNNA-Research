import Lean
import GainCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Shared,`Pulse,`GainCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Shared.inside
#print axioms CNNA.Shared.gram
#print axioms CNNA.Shared.orth
#print axioms CNNA.Shared.ab
#print axioms CNNA.Shared.ai
#print axioms CNNA.Shared.gain
#print axioms CNNA.Shared.norm
#print axioms CNNA.Shared.iso
#print axioms CNNA.Shared.reversible
#print axioms CNNA.Shared.still
#print axioms CNNA.Shared.before
#print axioms CNNA.Shared.law
#print axioms CNNA.Shared.diffFixed
#print axioms CNNA.Shared.threeKick
#print axioms CNNA.Shared.nextSum
#print axioms CNNA.Shared.arrive
#print axioms CNNA.Shared.bessel
#print axioms CNNA.Shared.loss
#print axioms CNNA.Shared.invariant
#print axioms CNNA.Shared.distribute
#print axioms CNNA.Shared.budget
#print axioms CNNA.Shared.sq
#print axioms CNNA.Shared.bound
#print axioms CNNA.Shared.grows
#print axioms CNNA.Shared.lower
#print axioms CNNA.Shared.noFloor
#print axioms CNNA.Shared.noLock
#print axioms CNNA.Shared.prep
#print axioms CNNA.Shared.dark
#print axioms CNNA.Shared.oneSquare
#print axioms CNNA.Shared.noSelection
#print axioms CNNA.Shared.outlet
#print axioms CNNA.Shared.hold
#print axioms CNNA.Shared.price
#print axioms CNNA.Pulse.home
#print axioms CNNA.Pulse.cross
#print axioms CNNA.Pulse.iso
#print axioms CNNA.Pulse.off
#print axioms CNNA.Pulse.route
#print axioms CNNA.Pulse.load
#print axioms CNNA.Pulse.advance
#print axioms CNNA.Pulse.feed
#print axioms CNNA.Pulse.transport
#print axioms CNNA.Pulse.first
#print axioms CNNA.Pulse.convert
#print axioms CNNA.Pulse.second
#print axioms CNNA.Pulse.lanes
#print axioms CNNA.Pulse.empty
#print axioms CNNA.Pulse.reset
#print axioms CNNA.Pulse.travel
#print axioms CNNA.Pulse.readings
#print axioms CNNA.Pulse.budget
#print axioms CNNA.Pulse.blank
#print axioms CNNA.Pulse.loaded
#print axioms CNNA.Pulse.twoSteps
#print axioms CNNA.Pulse.same
#print axioms CNNA.Pulse.opposite
#print axioms CNNA.Pulse.lone
#print axioms CNNA.Pulse.phase
#print axioms CNNA.Pulse.background
#print axioms CNNA.Pulse.cancellation
#print axioms CNNA.GainCheck.quietReserve
#print axioms CNNA.GainCheck.stepAdd
#print axioms CNNA.GainCheck.runAdd
#print axioms CNNA.GainCheck.runEnergy
#print axioms CNNA.GainCheck.noGain
#print axioms CNNA.GainCheck.crossTalk
#print axioms CNNA.GainCheck.waiting
#print axioms CNNA.GainCheck.onlyOuter
#print axioms CNNA.GainCheck.stepScale
#print axioms CNNA.GainCheck.late
#print axioms CNNA.Radiative.autonomous_release
