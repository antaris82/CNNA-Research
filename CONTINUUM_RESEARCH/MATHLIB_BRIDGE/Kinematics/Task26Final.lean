import Kinematics.CompatibilityImports
import Kinematics.Task26GLorLieAlgebra

/-!
# Task 26 — Final packaging, axiom check and dependency audit

This module records the closure status of Task 26.

## Principal endpoint

`Task26.groupLieAlgebraEquiv_gBLie :
    GroupLieAlgebra Task25.IGL Task25.GLc ≃ₗ⁅ℝ⁆ ↥Task10.gBLie`

## The exact Cayley-coordinate normalization

`Task26.groupLieBracket_eq` proves, for the genuine Mathlib group Lie bracket (the bracket of
left-invariant vector fields on `Task25.GLc`, available because of `Task25.lieGroup_GLc`):

`⁅v, w⁆ = 2 • (v w - w v)`   in the raw Task-25 Cayley chart coordinates,

i.e. `κ = +2` with the positive sign.  The constant is *derived*: it comes from the fact that the
chart expression of left translation by `cay y`, namely
`z ↦ (1 - y)⁻¹ (y + z) (1 + y z)⁻¹ (1 - y)`, has `z`-derivative `k ↦ (1 + y) k (1 - y)` at
`z = 0`; the resulting chart vector fields `y ↦ (1 + y) v (1 - y)` have derivative
`k ↦ k v - v k` at `y = 0`, and `lieBracket V W 0 = DW₀(V₀) - DV₀(W₀)` then produces
`(vw - wv) - (wv - vw) = 2 (vw - wv)`.

Equivalently `D₀ cay = 2 · id`: a tangent vector `v` in raw chart coordinates corresponds to the
ambient infinitesimal endomorphism `2 v`.  This is exactly the factor carried by
`Task26.cayleyNormalization`, so the Lie equivalence is *not* rescaled by hand.

## Status

```text
TASK 26 — AFFINE/POINCARÉ BRANCH II: CLOSED
INTRINSIC_LIE_ALGEBRA_RECOVERY: PROVED_INTRINSIC
```

## Dependency audit

The `#eval` below recomputes the set of *project* modules occurring in the transitive proof
closure of the principal endpoint.  It is
`Task9SpinFactor, Task10Base, Task10Bivector, Task25GLorTopology, Task25GLorCayley,
Task25GLorSmooth, Task26GLorLieAlgebra` — i.e. only the intrinsic spin-factor base, the Task-10
intrinsic `B_𝒮`-skew algebra, and the Task-25 intrinsic Lorentz Lie group.  No comparison layer
(`Task10Compare`, `Task10LieCompare`, `Task11*`, `SO13`, `PoincarePlus`, `Pauli`, `SL2`, …) and
no later branch occurs.
-/

open Task9 Task25 Task26

section Audit

open Lean in
/-- Transitive constant closure of a declaration. -/
private partial def task26Deps (env : Environment) : List Name → NameSet → NameSet
  | [], acc => acc
  | n :: rest, acc =>
    if acc.contains n then task26Deps env rest acc
    else
      let acc := acc.insert n
      match env.find? n with
      | some ci =>
        let cs := ci.type.getUsedConstants.toList ++
          (match ci.value? with | some v => v.getUsedConstants.toList | none => [])
        task26Deps env (cs ++ rest) acc
      | none => task26Deps env rest acc

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let deps := task26Deps env [`Task26.groupLieAlgebraEquiv_gBLie] {}
  let mut mods : Std.HashSet Name := {}
  for d in deps.toList do
    match env.getModuleFor? d with
    | some m => mods := mods.insert m
    | none => pure ()
  let proj := (mods.toList.filter (fun m => m.getRoot == `Kinematics)).map toString
  IO.println "Task 26 dependency audit — project modules in the proof closure:"
  IO.println (String.intercalate "\n" (proj.toArray.qsort (· < ·)).toList)

end Audit

/-! ## Axiom provenance -/

#print axioms Task26.glAlgLinearEquivGB
#print axioms Task26.icayE_cayE_mul
#print axioms Task26.hasFDerivAt_psiE
#print axioms Task26.mfderiv_cayGLtot_zero
#print axioms Task26.mulInvariantVectorField_eq
#print axioms Task26.inverse_mfderiv_cayGLtot
#print axioms Task26.lieBracket_lvfGA
#print axioms Task26.groupLieBracket_eq
#print axioms Task26.ambG_bracket
#print axioms Task26.PhiLin_map_lie
#print axioms Task26.groupLieAlgebraEquiv_gBLie
