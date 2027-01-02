import Lean
import RegisterCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Wave,`RegisterCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Wave.RegisterCheck.inner
#print axioms CNNA.Wave.RegisterCheck.dark
#print axioms CNNA.Wave.RegisterCheck.outward
#print axioms CNNA.Wave.RegisterCheck.reach
#print axioms CNNA.Wave.RegisterCheck.cross
#print axioms CNNA.Wave.RegisterCheck.unit
#print axioms CNNA.Wave.RegisterCheck.places
#print axioms CNNA.Wave.RegisterCheck.marks
#print axioms CNNA.Wave.RegisterCheck.flipPair
#print axioms CNNA.Wave.RegisterCheck.flipSelf
#print axioms CNNA.Wave.RegisterCheck.flipOn
#print axioms CNNA.Wave.RegisterCheck.flipBack
#print axioms CNNA.Wave.RegisterCheck.flipPass
#print axioms CNNA.Wave.RegisterCheck.writePair
#print axioms CNNA.Wave.RegisterCheck.pull
#print axioms CNNA.Wave.RegisterCheck.neverBoth
#print axioms CNNA.Wave.RegisterCheck.readA
#print axioms CNNA.Wave.RegisterCheck.readB
#print axioms CNNA.Wave.RegisterCheck.revisit
#print axioms CNNA.Wave.RegisterCheck.arms
