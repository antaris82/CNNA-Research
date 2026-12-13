import Kinematics.CompatibilityImports
import Kinematics.Task27HodgeLieSectors

/-!
# Task 27 — Final packaging, orientation remark, axiom check and dependency audit

## Principal endpoints

* `Task27.hodgeStar_lie_left`  : `⋆⁅x,y⁆ = ⁅⋆x, y⁆` on the real bivector Lie algebra `Λ²𝒮`;
* `Task27.hodgeStar_lie_right` : `⋆⁅x,y⁆ = ⁅x, ⋆y⁆`;
* `Task27.hodgeC_lie_left` / `Task27.hodgeC_lie_right` : the same identities for the
  scalar-extended operator `⋆_ℂ` and Mathlib's base-change Lie bracket on
  `Λ²_ℂ𝒮 = ℂ ⊗[ℝ] Λ²𝒮`;
* `Task27.lamPlus_lie_mem`, `Task27.lamMinus_lie_mem` : same-sector bracket closure;
* `Task27.lamPlus_lamMinus_lie_eq_zero` : the cross bracket vanishes;
* `Task27.task27_hodge_sector_lie_split` : the packaged conclusion.

Both real centroid identities hold with the **positive** sign: neither `⋆` nor `bracketL`
needed any change of normalisation, and no sign correction of the form `⋆⁅x,y⁆ = -⁅⋆x,y⁆`
occurs.  The computation is intrinsic: it goes through the six-coordinate presentation
`Task10.zmap` of `Λ²𝒮`, the explicit coordinate action `Task10.hodgeCoord` of `⋆`, and the
coordinate form `Task27.brCoord` of the Task-11 bracket `Task11.bracketL` (which is derived
here from `Task10.Phi0` and the intrinsic commutator, not from any matrix model).

## Status

```text
TASK 27 — BIVECTOR/LIE BRANCH: CLOSED
HODGE_SECTOR_LIE_SPLIT: PROVED_INTRINSIC
```

## Orientation boundary

`⋆` depends on the discrete orientation datum `Task10.volS`; the opposite orientation gives
`-⋆` (`Task10.hodgeStar_opposite_orientation`).  `Task27.orientation_reversal_swaps_sectors`
records the only effect of this on Task 27: the two eigenspaces are *exchanged*.  The
unordered decomposition into two commuting sectors is unaffected.

## Scope

This is a statement about the intrinsic pair (bivector Lie bracket, Hodge complex structure)
only.  Neither sector is identified with any standard Lie algebra here, and no field-theoretic
reading of the words "self-dual"/"anti-self-dual" is established.
-/

noncomputable section

namespace Task27

open Task9 Task10 Task11

/-! ## The packaged conclusion -/

/-- **Task 27 (main).**  The complexified bivector space is the direct sum of the two Hodge
eigenspaces; each sector is closed under the intrinsic Lie bracket, and the two sectors
commute. -/
theorem task27_hodge_sector_lie_split :
    IsCompl LamPlus LamMinus ∧
    (∀ x ∈ LamPlus, ∀ y ∈ LamPlus, ⁅x, y⁆ ∈ LamPlus) ∧
    (∀ x ∈ LamMinus, ∀ y ∈ LamMinus, ⁅x, y⁆ ∈ LamMinus) ∧
    (∀ x ∈ LamPlus, ∀ y ∈ LamMinus, ⁅x, y⁆ = 0) :=
  ⟨hodge_complex_split,
    fun _ hx _ hy => lamPlus_lie_mem hx hy,
    fun _ hx _ hy => lamMinus_lie_mem hx hy,
    fun _ hx _ hy => lamPlus_lamMinus_lie_eq_zero hx hy⟩

/-- **Task 27 (real centroid property).**  The Hodge operator lies in the centroid of the
intrinsic real bivector Lie algebra: it commutes with the bracket in either slot, with the
positive sign. -/
theorem task27_hodge_lie_centroid :
    (∀ x y : ⋀[ℝ]^2 Spin, hodgeStar ⁅x, y⁆ = ⁅hodgeStar x, y⁆) ∧
    (∀ x y : ⋀[ℝ]^2 Spin, hodgeStar ⁅x, y⁆ = ⁅x, hodgeStar y⁆) :=
  ⟨hodgeStar_lie_left, hodgeStar_lie_right⟩

/-! ## Orientation boundary -/

/-- **Task 27 (orientation).**  Replacing the orientation datum by its opposite replaces `⋆`
by `-⋆`, hence `⋆_ℂ` by `-⋆_ℂ`, and this exchanges the two sectors: the `+i` eigenspace of
`-⋆_ℂ` is `Λ²₋` and its `-i` eigenspace is `Λ²₊`.  The unordered pair of commuting sectors is
therefore orientation-independent. -/
theorem orientation_reversal_swaps_sectors :
    LinearMap.ker ((-hodgeC) - Complex.I • LinearMap.id) = LamMinus ∧
    LinearMap.ker ((-hodgeC) + Complex.I • LinearMap.id) = LamPlus := by
  have hsub : ∀ x : LamC,
      (-hodgeC - Complex.I • LinearMap.id : LamC →ₗ[ℂ] LamC) x = -hodgeC x - Complex.I • x :=
    fun _ => rfl
  have hadd : ∀ x : LamC,
      (-hodgeC + Complex.I • LinearMap.id : LamC →ₗ[ℂ] LamC) x = -hodgeC x + Complex.I • x :=
    fun _ => rfl
  constructor
  · ext x
    rw [LinearMap.mem_ker, hsub, mem_LamMinus_iff]
    constructor
    · intro h
      linear_combination (norm := module) (-1 : ℂ) • h
    · intro h
      rw [h]
      module
  · ext x
    rw [LinearMap.mem_ker, hadd, mem_LamPlus_iff]
    constructor
    · intro h
      linear_combination (norm := module) (-1 : ℂ) • h
    · intro h
      rw [h]
      module

end Task27

/-! ## Dependency audit -/

section Audit

open Lean in
/-- Transitive constant closure of a declaration. -/
private partial def task27Deps (env : Environment) : List Name → NameSet → NameSet
  | [], acc => acc
  | n :: rest, acc =>
    if acc.contains n then task27Deps env rest acc
    else
      let acc := acc.insert n
      match env.find? n with
      | some ci =>
        let cs := ci.type.getUsedConstants.toList ++
          (match ci.value? with | some v => v.getUsedConstants.toList | none => [])
        task27Deps env (cs ++ rest) acc
      | none => task27Deps env rest acc

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let deps := task27Deps env
    [`Task27.task27_hodge_sector_lie_split, `Task27.task27_hodge_lie_centroid] {}
  let mut mods : Std.HashSet Name := {}
  for d in deps.toList do
    match env.getModuleFor? d with
    | some m => mods := mods.insert m
    | none => pure ()
  let proj := (mods.toList.filter (fun m => m.getRoot == `Kinematics)).map toString
  IO.println "Task 27 dependency audit — project modules in the proof closure:"
  IO.println (String.intercalate "\n" (proj.toArray.qsort (· < ·)).toList)

end Audit

/-! ## Axiom provenance -/

#print axioms Task27.Phi0_zmap_apply_explicit
#print axioms Task27.bracketL_zmap
#print axioms Task27.hodgeStar_lie_left
#print axioms Task27.hodgeStar_lie_right
#print axioms Task27.hodgeC_lie_left
#print axioms Task27.hodgeC_lie_right
#print axioms Task27.lamPlus_lie_mem
#print axioms Task27.lamMinus_lie_mem
#print axioms Task27.lamPlus_lamMinus_lie_eq_zero
#print axioms Task27.LamPlusLie
#print axioms Task27.LamMinusLie
#print axioms Task27.LamPlusIdeal
#print axioms Task27.LamMinusIdeal
#print axioms Task27.task27_hodge_lie_centroid
#print axioms Task27.task27_hodge_sector_lie_split
#print axioms Task27.orientation_reversal_swaps_sectors
