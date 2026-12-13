import Lean
import Kinematics.CompatibilityImports
import Kinematics.Task9Pauli
import Kinematics.Task9Wide
import Kinematics.Task9Freeze

/-!
# Task 9, Part M : mechanical no-target-leakage audit for the *purely real* layer

This file repeats, for the new Task-9 objects, the mechanical audit performed for Task 8 in
`Task8Audit.lean`.

For each definition that Task 9 claims to be *purely real* — the spin factor `𝒮`, its Jordan
product, trace, norm, bilinear form and square cone, the Euclidean data `bil3`, `q3`, the
Clifford algebra `Cl₃(ℝ)`, its generators, the pseudoscalar `ω`, the embedding of the spin
factor, and the sector/cross-channel elements — we compute the dependency closure, expanding
recursively through all declarations of this project and recording (but not expanding)
Lean/Mathlib constants.  We then check that none of the following occurs:

* `Complex`, `Complex.I` — no complex scalars;
* `Matrix`, `Matrix.det`, `Matrix.PosSemidef`, `Matrix.trace` — no `M₂(ℂ)`, determinant or
  positive-semidefiniteness;
* `Herm2.hMat`, `Herm2.coordsOf`, `Herm2.hermCoordEquiv`, `Herm2.Qform`, `Herm2.M2`,
  `Herm2.Herm` — the Hermitian carrier is not used to define the real precursor;
* `Mink4.IsLorentz`, `Mink4.IsSO13Plus`, `Mink4.SO13Plus`, `Mink4.Q4`, `Mink4.J4`,
  `Carrier.IsDetConeAut`, `Carrier.DetConeAut`, `Carrier.PSDCone`, `Carrier.FutureCone`,
  `Task8.Nintr`, `Task8.Bintr`, `Task8.ConeJ`, `Task8.JordanConeAut` — no Lorentz data.

Positive controls are included so that the audit is known to be sensitive rather than
vacuous: the *comparison* theorems (`Task9.spin_jordan_equiv_herm`, `Task9.rho_omega`) must
mention the standard objects.

If any check fails, this file fails to compile.
-/

open Lean Elab Command

namespace Task9Audit

/-- Constants belonging to this project (expanded recursively by the audit). -/
def isProjectConst (c : Name) : Bool :=
  [`Task9, `Task8, `Task7, `Carrier, `Herm2, `Mink4, `SpinLorentz, `MatrixUnits, `Action,
    `Lorentz].any (fun p => p.isPrefixOf c)

/-- Project-transitive, Mathlib-shallow dependency closure. -/
partial def collectDeps (env : Environment) (n : Name) (acc : NameSet) : NameSet :=
  if acc.contains n then acc
  else
    let acc := acc.insert n
    match env.find? n with
    | some ci =>
        let cs := ci.type.getUsedConstants ++ ((ci.value? true).map Expr.getUsedConstants).getD #[]
        cs.foldl (fun a c => if isProjectConst c then collectDeps env c a else a.insert c) acc
    | none => acc

/-- Constants that must not occur in the purely real construction layer. -/
def forbidden : List Name :=
  [`Complex, `Complex.I,
   `Matrix, `Matrix.det, `Matrix.PosSemidef, `Matrix.trace,
   `Herm2.M2, `Herm2.Herm, `Herm2.hMat, `Herm2.coordsOf, `Herm2.hermCoordEquiv, `Herm2.Qform,
   `Mink4.IsLorentz, `Mink4.IsSO13Plus, `Mink4.SO13Plus, `Mink4.Q4, `Mink4.J4,
   `Carrier.IsDetConeAut, `Carrier.DetConeAut, `Carrier.PSDCone, `Carrier.FutureCone,
   `Task8.Nintr, `Task8.Bintr, `Task8.ConeJ, `Task8.JordanConeAut]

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
  -- positive controls
  auditPositive env `Task9.spin_jordan_equiv_herm `Herm2.hMat
  auditPositive env `Task9.rho_omega `Complex.I
  auditPositive env `Task9.cliffordEquivM2 `Matrix
  -- the real spin-factor layer (Part C, D)
  auditDecl env `Task9.Spin forbidden
  auditDecl env `Task9.sip forbidden
  auditDecl env `Task9.sJ forbidden
  auditDecl env `Task9.sOne forbidden
  auditDecl env `Task9.strS forbidden
  auditDecl env `Task9.NS forbidden
  auditDecl env `Task9.BS forbidden
  auditDecl env `Task9.ConeS forbidden
  auditDecl env `Task9.IsCentroid forbidden
  auditDecl env `Task9.evec forbidden
  -- the real Clifford layer (Part E)
  auditDecl env `Task9.bil3 forbidden
  auditDecl env `Task9.q3 forbidden
  auditDecl env `Task9.Cl3 forbidden
  auditDecl env `Task9.cle forbidden
  auditDecl env `Task9.omega forbidden
  auditDecl env `Task9.spinToCl forbidden
  -- the sector / cross-channel layer (Part H)
  auditDecl env `Task9.pSec forbidden
  auditDecl env `Task9.qSec forbidden
  auditDecl env `Task9.eCross forbidden

end Task9Audit
