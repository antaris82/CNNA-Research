import Lean
import ReturnCheck
import Phase3_0269.DarkThreshold
import Phase3_0190.GenesisFoilResidualRace
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Return,`ReturnCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Return.ar
#print axioms CNNA.Return.ready
#print axioms CNNA.Return.separate
#print axioms CNNA.Return.outside
#print axioms CNNA.Return.belowLab
#print axioms CNNA.Return.sub
#print axioms CNNA.Return.liftCut
#print axioms CNNA.Return.arm
#print axioms CNNA.Return.housed
#print axioms CNNA.Return.home
#print axioms CNNA.Return.apart
#print axioms CNNA.Return.vo
#print axioms CNNA.Return.vv
#print axioms CNNA.Return.inert
#print axioms CNNA.Return.idle
#print axioms CNNA.Return.norm
#print axioms CNNA.Return.swapV
#print axioms CNNA.Return.skipV
#print axioms CNNA.Return.skipO
#print axioms CNNA.Return.isometry
#print axioms CNNA.Return.budget
#print axioms CNNA.Return.add
#print axioms CNNA.Return.scale
#print axioms CNNA.Return.routeO
#print axioms CNNA.Return.routeV
#print axioms CNNA.Return.routeMix
#print axioms CNNA.Return.tick
#print axioms CNNA.Return.launch
#print axioms CNNA.Return.ingress
#print axioms CNNA.Return.respond
#print axioms CNNA.Return.echo
#print axioms CNNA.Return.outsideV
#print axioms CNNA.Return.backIn
#print axioms CNNA.Return.leaves
#print axioms CNNA.Return.unit
#print axioms CNNA.Return.outLab
#print axioms CNNA.Return.unseen
#print axioms CNNA.Return.fixed
#print axioms CNNA.Return.splitEnv
#print axioms CNNA.Return.advance
#print axioms CNNA.Return.stored
#print axioms CNNA.Return.ov
#print axioms CNNA.Return.ba
#print axioms CNNA.Return.bb
#print axioms CNNA.Return.readings
#print axioms CNNA.Return.permanent
#print axioms CNNA.Return.present
#print axioms CNNA.Return.both
#print axioms CNNA.Return.drainTest
#print axioms CNNA.Return.environmentalSignal
#print axioms CNNA.Return.sourceBudget
#print axioms CNNA.Return.tickOne
#print axioms CNNA.Return.threeA
#print axioms CNNA.Return.threeB
#print axioms CNNA.Return.threeExterior
#print axioms CNNA.ReturnCheck.stepZero
#print axioms CNNA.ReturnCheck.older
#print axioms CNNA.ReturnCheck.front
#print axioms CNNA.ReturnCheck.four
#print axioms CNNA.ReturnCheck.spread
#print axioms CNNA.ReturnCheck.twice
#print axioms CNNA.ReturnCheck.law
#print axioms CNNA.ReturnCheck.reads
#print axioms CNNA.ReturnCheck.orbitLaw
#print axioms CNNA.ReturnCheck.joinOrbit
#print axioms CNNA.ReturnCheck.apartOrbit
#print axioms CNNA.ReturnCheck.clearSum
#print axioms CNNA.ReturnCheck.firstStep
#print axioms CNNA.ReturnCheck.noInterference
#print axioms CNNA.ReturnCheck.runAdditive
#print axioms CNNA.ReturnCheck.commonOutlet
#print axioms CNNA.DarkFeedback.omega_attained
#print axioms CNNA.DarkThreshold.feasible_iff
#print axioms LocalStar.Rootless.ff_foil_residual_calibrated_sum_both
