import Lean
import LocalCheck
import Residual
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Outlet,`Residual,`LocalCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Outlet.LocalCheck.runAdd
#print axioms CNNA.Outlet.LocalCheck.readAdd
#print axioms CNNA.Outlet.LocalCheck.anyRules
#print axioms CNNA.Outlet.LocalCheck.single
#print axioms CNNA.Outlet.LocalCheck.scaledReady
#print axioms CNNA.Outlet.LocalCheck.direct
#print axioms CNNA.Outlet.LocalCheck.both
#print axioms CNNA.Outlet.LocalCheck.localElectronics
#print axioms CNNA.Outlet.LocalCheck.adaptive
#print axioms CNNA.Outlet.LocalCheck.complementary
#print axioms CNNA.Outlet.LocalCheck.threeStations
#print axioms CNNA.Outlet.LocalCheck.grouped
#print axioms CNNA.Outlet.LocalCheck.pulseSum
#print axioms CNNA.Outlet.LocalCheck.sameInput
