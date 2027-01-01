import Lean
import TransferCheck
import Joint
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Joint,`Geometry,`Contact,`TransferCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Joint.criterion
#print axioms CNNA.Joint.symmetry
#print axioms CNNA.Geometry.inputResult
#print axioms CNNA.Geometry.outputExcluded
#print axioms CNNA.Contact.noLorentz
#print axioms CNNA.Contact.noSwitch
#print axioms CNNA.Contact.signedInvariant
#print axioms CNNA.TransferCheck.transferForm
#print axioms CNNA.TransferCheck.transferMatrix
#print axioms CNNA.TransferCheck.eventuallyConstant
