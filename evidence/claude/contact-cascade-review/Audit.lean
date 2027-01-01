import Lean
import DriveCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Cascade,`Propagation,`Series,`DriveCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Propagation.measured
#print axioms CNNA.Propagation.lossless
#print axioms CNNA.Cascade.transient
#print axioms CNNA.Series.series
#print axioms CNNA.DriveCheck.alternatingRatio
#print axioms CNNA.DriveCheck.alternatingExists
#print axioms CNNA.DriveCheck.nextCycle
