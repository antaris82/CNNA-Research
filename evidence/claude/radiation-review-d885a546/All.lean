import Lean
import PacketCorrelation
import FundedRead
import FundedTail
import FundedPhase
import FundedDecoder
import FundedWindow
import FundedFlux
import ProtectedClock
import AxisCurrent
import CurrentTransport
import RadiationBridge
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let new : Array Name := #[`PacketCorrelation,`FundedRead,`FundedTail,`FundedPhase,`FundedDecoder,`FundedWindow,`FundedFlux,`ProtectedClock,`AxisCurrent,`CurrentTransport,`RadiationBridge]
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let md := env.header.moduleNames[idx.toNat]!
      if new.contains md then
        let ax ← Lean.collectAxioms n
        let ok := if ax.all (fun a => a == `propext || a == `Quot.sound) then "ok" else "BAD"
        out := out.push s!"{ok}\t{md}\t{n}\t{if ci matches .thmInfo _ then "theorem" else "other"}\t{if n.isInternalDetail then "internal" else "public"}\t{ax.toList}"
  for l in out.qsort (· < ·) do IO.println l
