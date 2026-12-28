import Lean
import BinaryGain
import DecimalSpec
open Lean Elab Command in
set_option maxHeartbeats 0 in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  let new : Array Name := #[`BinaryDigits, `NativeDecimal, `BinaryOrder, `DriverArguments, `BinaryPort, `DecimalSpec, `BinaryRun, `BinaryTrace, `BinaryGain]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[idx.toNat]!
      if new.contains md then
        let ax ← Lean.collectAxioms n
        let k := if ci matches .thmInfo _ then "theorem" else "other"
        let i := if n.isInternalDetail then "internal" else "public"
        let ok := if ax.all (fun a => a == `propext || a == `Quot.sound) then "ok" else "BAD"
        out := out.push s!"{ok}\t{md}\t{n}\t{k}\t{i}\t{ax.toList}"
  for l in out.qsort (· < ·) do IO.println l
  if env.header.moduleNames.any (fun m => m == `CompareDecimal || m == `Mathlib) then throwError "foreign import"

