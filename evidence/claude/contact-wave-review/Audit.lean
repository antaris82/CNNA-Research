import Lean
import ClockCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Wave,`ClockCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Wave.delay
#print axioms CNNA.Wave.energy
#print axioms CNNA.Wave.overlap
#print axioms CNNA.Wave.adj
#print axioms CNNA.Wave.correlation
#print axioms CNNA.Wave.endpoint
#print axioms CNNA.Wave.sharp
#print axioms CNNA.Wave.finiteLaw
#print axioms CNNA.Wave.initial
#print axioms CNNA.Wave.headRead
#print axioms CNNA.Wave.step
#print axioms CNNA.Wave.quietAfter
#print axioms CNNA.Wave.window
#print axioms CNNA.Wave.sustained
#print axioms CNNA.Wave.packetResponse
#print axioms CNNA.Wave.shiftedK
#print axioms CNNA.Wave.zeroResponse
#print axioms CNNA.Wave.missed
#print axioms CNNA.Wave.aliasing
#print axioms CNNA.Wave.nextDelta
#print axioms CNNA.Wave.portsRead
#print axioms CNNA.Wave.follows
#print axioms CNNA.Wave.coldComparison
#print axioms CNNA.Wave.delayedComparison
#print axioms CNNA.ClockCheck.twoSteps
#print axioms CNNA.ClockCheck.delayOnly
#print axioms CNNA.ClockCheck.packetDelay
