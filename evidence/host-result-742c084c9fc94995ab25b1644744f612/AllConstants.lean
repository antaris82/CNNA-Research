import Lean
import Phase3_0268.CellLayerLimit
import Phase3_0268.CellNamedLayer
import Phase3_0268.CellLayerInverse
import Phase3_0268.CellAutonomousStep
import Phase3_0268.CellGlobalOrbit
import Phase3_0268.CellLinear
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  let new : Array Name := #[`Phase3_0268.CellLayerLimit,`Phase3_0268.CellNamedLayer,`Phase3_0268.CellLayerInverse,`Phase3_0268.CellAutonomousStep,`Phase3_0268.CellGlobalOrbit,`Phase3_0268.CellLinear]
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
