import FRegression
import FNative
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mods := #[`RootChain,`Quadratic,`Boundaries,`Deflation,`RootLimit,`LeadingCoefficient,`ApproximateSplit,`Scan,`FOrder,`FScale,`FSearch,`FMod,`FDirection,`FLeading,`FBound,`FResidual,`FNear,`FNames,`FRoot,`FFactors,`FDisc,`FLists,`FCoeffs,`FNative,`FRegression]
  let mut n : Nat := 0; let mut t : Nat := 0; let mut bad : Array Name := #[]; let mut ax : NameSet := {}; let mut nc : Array Name := #[]
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "{m}"
    for c in env.header.moduleData[i.toNat]!.constNames do
      n := n+1
      if let some (.thmInfo _) := env.find? c then t := t+1
      if isNoncomputable env c then nc := nc.push c
      for a in ← liftCoreM (collectAxioms c) do
        ax := ax.insert a
        unless a == ``propext || a == ``Quot.sound do bad := bad.push c
  logInfo m!"Konstanten {n} Theoreme {t} Axiome {ax.toList} verboten {bad} noncomputable {nc}"
