import Lean.Elab.Command
import Lean.Util.CollectAxioms
import OmegaExample
import CurrentLine
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let ms := #[`EffectiveStar,`ResponseReturn,`BoundaryPair,`OmegaExample,`CurrentCut,`CurrentMinima,`CurrentAngle,`CurrentRank,`CurrentLine]
  let mut th := 0; let mut all := 0; let mut bad := 0; let mut priv := 0
  let mut out := #[]
  for (c,ci) in env.constants.map₁.toList do
    match env.getModuleIdxFor? c with
    | none => pure ()
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if ms.contains m then
        all := all+1
        if ci matches .thmInfo _ then th := th+1
        if ci matches .axiomInfo _ then bad := bad+1
        let ax ← liftCoreM (collectAxioms c)
        for a in ax do
          unless a == ``propext || a == ``Quot.sound do bad := bad+1; logInfo m!"BAD {c} {a}"
        out := out.push (toString c)
  IO.FS.writeFile "consts.txt" ("\n".intercalate out.toList)
  logInfo m!"constants {all} theorems {th} bad {bad}"
