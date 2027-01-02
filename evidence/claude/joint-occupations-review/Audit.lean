import Lean
import PairCheck
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut bad : Nat := 0
  for m in [`Joint,`PairCheck] do
    let some i := env.getModuleIdx? m | throwError "fehlt"
    let mut a : Nat := 0; let mut b : Nat := 0
    for c in env.header.moduleData[i.toNat]!.constNames do
      a := a+1
      if let some (.thmInfo _) := env.find? c then b := b+1
      for x in ← liftCoreM (collectAxioms c) do
        unless x == ``propext || x == ``Quot.sound do bad := bad+1; logInfo m!"{c}: {x}"
    logInfo m!"{m}: {a} Konstanten, {b} Theoreme"
  logInfo m!"fremde Axiome: {bad}"
#print axioms CNNA.Joint.PairCheck.lowFirst_cert
#print axioms CNNA.Joint.PairCheck.highFirst_cert
#print axioms CNNA.Joint.PairCheck.lowLast_cert
#print axioms CNNA.Joint.PairCheck.highLast_cert
#print axioms CNNA.Joint.PairCheck.area_cert
#print axioms CNNA.Joint.PairCheck.areaBack_cert
#print axioms CNNA.Joint.PairCheck.lowFirst
#print axioms CNNA.Joint.PairCheck.highFirst
#print axioms CNNA.Joint.PairCheck.lowLast
#print axioms CNNA.Joint.PairCheck.highLast
#print axioms CNNA.Joint.PairCheck.area
#print axioms CNNA.Joint.PairCheck.areaBack
#print axioms CNNA.Joint.PairCheck.splitTurned
#print axioms CNNA.Joint.PairCheck.slotTurned
#print axioms CNNA.Joint.PairCheck.idle
#print axioms CNNA.Joint.PairCheck.splitPair
#print axioms CNNA.Joint.PairCheck.leftPair
#print axioms CNNA.Joint.PairCheck.rightPair
#print axioms CNNA.Joint.PairCheck.orbitPair
#print axioms CNNA.Joint.PairCheck.twoPair
#print axioms CNNA.Joint.PairCheck.doubleRecord
#print axioms CNNA.Joint.PairCheck.repeated
#print axioms CNNA.Joint.PairCheck.lasting
#print axioms CNNA.Joint.PairCheck.closed
#print axioms CNNA.Joint.PairCheck.skewRead
#print axioms CNNA.Joint.PairCheck.skewCarried
#print axioms CNNA.Joint.PairCheck.doubleSkew
