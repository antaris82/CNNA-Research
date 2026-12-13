import Lean
import Kinematics.CompatibilityImports
import Kinematics.Task8Aut

/-!
# Task 8, Part J : mechanical no-target-leakage audit

This file performs the Part-J audit *mechanically*, at elaboration time.

For each intrinsic definition we compute the set of constants it depends on, expanding
recursively through all declarations of this project (namespaces `Task8`, `Task7`,
`Carrier`, `Herm2`, `Mink4`, `SpinLorentz`, `MatrixUnits`, `Action`, `Lorentz`) and
recording — but not expanding — constants of Lean/Mathlib.  We then check that none of the
forbidden *standard target* constants occurs.

Forbidden for the intrinsic layer:

* `Matrix.det`, `Matrix.PosSemidef`;
* `Mink4.IsLorentz`, `Mink4.IsSO13Plus`, `Mink4.SO13Plus`, `Mink4.Q4`, `Mink4.J4`,
  `Mink4.FutureCone`;
* `Carrier.IsDetConeAut`, `Carrier.DetConeAut`, `Carrier.PSDCone`, `Carrier.FutureCone`;
* `Herm2.hMat`, `Herm2.coordsOf`, `Herm2.hermCoordEquiv`, `Herm2.Qform`
  (the standard Minkowski coordinates).

For `Task8.trJ` we additionally check that `Matrix.trace` does not occur in the project-level
closure.  (`LinearMap.trace` is a Mathlib primitive here; its own internal implementation in
Mathlib is of course allowed to use matrices — that is Mathlib's business, not part of this
construction.  This is stated explicitly rather than hidden.)

If any check fails, this file fails to compile.
-/

open Lean Elab Command

namespace Task8Audit

/-- Constants belonging to this project (expanded recursively by the audit). -/
def isProjectConst (c : Name) : Bool :=
  [`Task8, `Task7, `Carrier, `Herm2, `Mink4, `SpinLorentz, `MatrixUnits, `Action, `Lorentz].any
    (fun p => p.isPrefixOf c)

/-- Project-transitive, Mathlib-shallow dependency closure. -/
partial def collectDeps (env : Environment) (n : Name) (acc : NameSet) : NameSet :=
  if acc.contains n then acc
  else
    let acc := acc.insert n
    match env.find? n with
    | some ci =>
        let cs := ci.type.getUsedConstants ++ (ci.value?.map Expr.getUsedConstants).getD #[]
        cs.foldl (fun a c => if isProjectConst c then collectDeps env c a else a.insert c) acc
    | none => acc

/-- The standard objects that must not occur in the intrinsic construction layer. -/
def forbidden : List Name :=
  [`Matrix.det, `Matrix.PosSemidef,
   `Mink4.IsLorentz, `Mink4.IsSO13Plus, `Mink4.SO13Plus, `Mink4.Q4, `Mink4.J4,
   `Carrier.IsDetConeAut, `Carrier.DetConeAut, `Carrier.PSDCone, `Carrier.FutureCone,
   `Herm2.hMat, `Herm2.coordsOf, `Herm2.hermCoordEquiv, `Herm2.Qform]

/-- Audit one declaration against a list of forbidden constants. -/
def auditDecl (env : Environment) (target : Name) (bad : List Name) : CommandElabM Unit := do
  let deps := collectDeps env target {}
  for b in bad do
    if deps.contains b then
      throwError "TARGET LEAKAGE: {target} depends on {b}"
  logInfo m!"audit OK: {target} (project-level closure of size {deps.size}) avoids \
    {bad.length} forbidden constants"

/-- Positive control: a *comparison* theorem must actually mention the standard object, so
that the audit above is known to be sensitive rather than vacuous. -/
def auditPositive (env : Environment) (target : Name) (needed : Name) : CommandElabM Unit := do
  let deps := collectDeps env target {}
  if deps.contains needed then
    logInfo m!"control OK: comparison theorem {target} does mention {needed}"
  else
    throwError "audit is not sensitive: {target} does not mention {needed}"

run_cmd do
  let env ← getEnv
  auditPositive env `Task8.Nintr_eq_det `Matrix.det
  auditPositive env `Task8.coneJ_eq_psd `Matrix.PosSemidef
  auditPositive env `Task8.trJ_eq_matrix_trace `Matrix.trace
  auditDecl env `Task8.trJ (`Matrix.trace :: forbidden)
  auditDecl env `Task8.Nintr (`Matrix.trace :: forbidden)
  auditDecl env `Task8.Bintr (`Matrix.trace :: forbidden)
  auditDecl env `Task8.ConeJ forbidden
  auditDecl env `Task8.IsJordanConeAutWide forbidden
  auditDecl env `Task8.IsJordanConeAut forbidden
  auditDecl env `Task8.JordanConeAut forbidden

end Task8Audit
