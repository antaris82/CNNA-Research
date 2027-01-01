import Lean
import RecordCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Twin,`RecordCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Twin.bankFix
#print axioms CNNA.Twin.fixed
#print axioms CNNA.Twin.left
#print axioms CNNA.Twin.rhs
#print axioms CNNA.Twin.zeroAcross
#print axioms CNNA.Twin.cuts
#print axioms CNNA.Twin.emit
#print axioms CNNA.Twin.sz
#print axioms CNNA.Twin.bankOnly
#print axioms CNNA.Twin.mem
#print axioms CNNA.Twin.exchange
#print axioms CNNA.Twin.release
#print axioms CNNA.Twin.law
#print axioms CNNA.Twin.archives
#print axioms CNNA.Twin.cost
#print axioms CNNA.Twin.total
#print axioms CNNA.Twin.localBalance
#print axioms CNNA.Twin.ledger
#print axioms CNNA.Twin.pad
#print axioms CNNA.Twin.history
#print axioms CNNA.Twin.translate
#print axioms CNNA.Twin.firstTwo
#print axioms CNNA.Twin.invariant
#print axioms CNNA.Twin.pure
#print axioms CNNA.Twin.recordEnergy
#print axioms CNNA.Twin.permanent
#print axioms CNNA.Twin.occupied
#print axioms CNNA.RecordCheck.blind
#print axioms CNNA.RecordCheck.stepZero
#print axioms CNNA.RecordCheck.exterior
#print axioms CNNA.RecordCheck.lostMode
#print axioms CNNA.RecordCheck.double
#print axioms CNNA.RecordCheck.doubleVec
#print axioms CNNA.RecordCheck.environment
#print axioms CNNA.RecordCheck.roundAdditive
#print axioms CNNA.RecordCheck.more
#print axioms CNNA.RecordCheck.majority
