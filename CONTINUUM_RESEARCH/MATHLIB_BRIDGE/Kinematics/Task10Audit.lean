import Lean
import Kinematics.CompatibilityImports
import Kinematics.Task10Base
import Kinematics.Task10Causal
import Kinematics.Task10Affine
import Kinematics.Task10Hyperbolic
import Kinematics.Task10Shell
import Kinematics.Task10Bivector
import Kinematics.Task10Lie
import Kinematics.Task10LieCompare
import Kinematics.Task10Hodge

/-!
# Task 10, Part M : mechanical no-target-leakage audit

This file repeats, for the Task-10 branches, the mechanical audit performed in
`Task8Audit.lean` and `Task9Audit.lean`.

For every *intrinsic* Task-10 definition — the causal relations, the affine/translation
data, the unit future shell, the exterior square, the intrinsic skew algebra `𝔤_B` and the
map `Φ` — we compute the dependency closure (expanding recursively through all declarations
of this project, recording but not expanding Lean/Mathlib constants) and check that none of
the standard comparison targets occurs:

* `Mink4.IsLorentz`, `Mink4.IsSO13Plus`, `Mink4.SO13Plus`, `Mink4.J4`, `Mink4.Q4` — no
  standard Lorentz matrix group or Minkowski matrix;
* `Task10.PoincarePlus`, `Task10.so13Act`, `Task10.translEquiv`, `Task10.matToLin` — no
  pre-existing Poincaré group;
* `Task10.so13Mat`, `Task10.endToMat` — no standard `so(1,3)` matrix Lie algebra;
* `Herm2.Herm`, `Herm2.hMat`, `Herm2.hermCoordEquiv`, `Complex`, `Matrix.det`,
  `Carrier.DetConeAut`, `Task8.JordanConeAut` — no complex/Hermitian carrier and no
  determinant-based automorphism group;
* `Task9.spinToVec`, `Task9.toHerm` — no external coordinate system.

As in Tasks 8–9 the audit is applied to **definitions** (a definition is what fixes the
mathematical content of a branch); comparison theorems are of course allowed — and required —
to mention the standard objects, which is what the positive controls below verify.

If any check fails, this file fails to compile.
-/

open Lean Elab Command

namespace Task10Audit

/-- Constants belonging to this project (expanded recursively by the audit). -/
def isProjectConst (c : Name) : Bool :=
  [`Task10, `Task9, `Task8, `Task7, `Carrier, `Herm2, `Mink4, `SpinLorentz, `MatrixUnits,
    `Action, `Lorentz].any (fun p => p.isPrefixOf c)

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

/-- Constants that must not occur in an intrinsic Task-10 definition. -/
def forbidden : List Name :=
  [`Mink4.IsLorentz, `Mink4.IsSO13Plus, `Mink4.SO13Plus, `Mink4.J4, `Mink4.Q4,
   `Task10.PoincarePlus, `Task10.so13Act, `Task10.translEquiv, `Task10.matToLin,
   `Task10.so13Mat, `Task10.endToMat,
   `Herm2.Herm, `Herm2.hMat, `Herm2.hermCoordEquiv, `Complex, `Matrix.det,
   `Carrier.DetConeAut, `Carrier.IsDetConeAut, `Task8.JordanConeAut, `Task8.Nintr,
   `Task9.spinToVec, `Task9.toHerm]

/-- Audit one declaration against a list of forbidden constants. -/
def auditDecl (env : Environment) (target : Name) (bad : List Name) : CommandElabM Unit := do
  let deps := collectDeps env target {}
  for b in bad do
    if deps.contains b then
      throwError "TARGET LEAKAGE: {target} depends on {b}"
  logInfo m!"audit OK: {target} (project-level closure of size {deps.size}) avoids \
    {bad.length} forbidden constants"

/-- Positive control: a *comparison* declaration must actually mention the standard object,
so that the audit above is known to be sensitive rather than vacuous. -/
def auditPositive (env : Environment) (target : Name) (needed : Name) : CommandElabM Unit := do
  let deps := collectDeps env target {}
  if deps.contains needed then
    logInfo m!"control OK: comparison declaration {target} does mention {needed}"
  else
    throwError "audit is not sensitive: {target} does not mention {needed}"

run_cmd do
  let env ← getEnv
  -- positive controls: the comparison layer *must* hit the forbidden constants
  auditPositive env `Task10.glorMulEquivSO13Plus `Mink4.SO13Plus
  auditPositive env `Task10.gpMulEquivPoincare `Task10.PoincarePlus
  auditPositive env `Task10.gBEquivSo13 `Task10.so13Mat
  auditPositive env `Task10.gBEquivSo13 `Mink4.J4
  auditPositive env `Task10.endToMat `Task9.spinToVec
  auditPositive env `Task10.spinHermConj `Herm2.Herm
  -- Part A : the frozen intrinsic endpoint
  auditDecl env `Task10.IntFuture forbidden
  auditDecl env `Task10.IsGLorWide forbidden
  auditDecl env `Task10.IsGLor forbidden
  auditDecl env `Task10.GLor forbidden
  -- Branch 1 : affine / Poincaré
  auditDecl env `Task10.Transl forbidden
  auditDecl env `Task10.linMulAut forbidden
  auditDecl env `Task10.glorAct forbidden
  auditDecl env `Task10.GP forbidden
  auditDecl env `Task10.eventTorsor forbidden
  auditDecl env `Task10.pact forbidden
  -- Branch 2 : causal order
  auditDecl env `Task10.CLe forbidden
  auditDecl env `Task10.CLt forbidden
  auditDecl env `Task10.RelClassPos forbidden
  auditDecl env `Task10.RelClassZero forbidden
  auditDecl env `Task10.RelClassNeg forbidden
  auditDecl env `Task10.AlexandrovInterval forbidden
  -- Branch 3 : unit future shell
  auditDecl env `Task10.Shell forbidden
  auditDecl env `Task10.boostFun forbidden
  auditDecl env `Task10.boostLin forbidden
  auditDecl env `Task10.StabOne forbidden
  auditDecl env `Task10.RotV forbidden
  auditDecl env `Task10.rotToSpin forbidden
  auditDecl env `Task10.spinToRot forbidden
  auditDecl env `Task10.rapidityPoint forbidden
  -- Branch 4 : bivectors and the intrinsic Lie algebra
  auditDecl env `Task10.wedge forbidden
  auditDecl env `Task10.Kend forbidden
  auditDecl env `Task10.Kalt forbidden
  auditDecl env `Task10.gB forbidden
  auditDecl env `Task10.gBLie forbidden
  auditDecl env `Task10.Phi0 forbidden
  auditDecl env `Task10.Phi forbidden
  auditDecl env `Task10.bvec forbidden
  auditDecl env `Task10.zmap forbidden
  auditDecl env `Task10.psi forbidden
  auditDecl env `Task10.bivectorEquivSkew forbidden
  -- Branch F : the Hodge operator.  (This branch *does* use the frame volume form `volS`,
  -- which is the orientation datum; the audit certifies only that no standard Hodge/Lorentz
  -- target object is used.)
  auditDecl env `Task10.volS forbidden
  auditDecl env `Task10.volAlt forbidden
  auditDecl env `Task10.volPair forbidden
  auditDecl env `Task10.hodgeFun forbidden
  auditDecl env `Task10.hodgeAlt forbidden
  auditDecl env `Task10.hodgeStar forbidden

end Task10Audit
