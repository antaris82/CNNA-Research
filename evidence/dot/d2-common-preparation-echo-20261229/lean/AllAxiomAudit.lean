import Lean
import AuxEchoRun
open Lean Elab Command
set_option maxHeartbeats 0 in
#eval show CommandElabM Unit from do
  let e ← getEnv
  let mods := #[`ClockCoupling, `AuxGeometry, `AuxCovariance, `AuxEchoRun]
  let mut seen : Array Name := #[]
  let mut rows : Array String := #[]
  for i in [:e.header.moduleData.size] do
    let m := e.header.moduleNames[i]!
    if mods.contains m then
      seen := seen.push m
      for ci in e.header.moduleData[i]!.constants do
        let a ← Lean.collectAxioms ci.name
        unless a.toList.all (fun ax => ax == `propext || ax == `Quot.sound) do
          throwError "disallowed axiom {ci.name} {a.toList}"
        rows := rows.push s!"{m}\t{ci.name}\t{a.toList}"
  for m in mods do
    unless seen.contains m do throwError "missing module {m}"
  for l in rows.qsort (· < ·) do IO.println l
