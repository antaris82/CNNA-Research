import Lean
import Geometry
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == `Geometry then
        let axs ← Lean.collectAxioms n
        if axs.any (fun a => a != `propext && a != `Quot.sound) then
          throwError "disallowed axiom at {n}: {axs.toList}"
        out := out.push s!"AXIOMS\t{n}\t{axs.toList}"
  if out.isEmpty then throwError "empty"
  for l in out.qsort (· < ·) do IO.println l
  IO.println s!"COUNT\t{out.size}"
