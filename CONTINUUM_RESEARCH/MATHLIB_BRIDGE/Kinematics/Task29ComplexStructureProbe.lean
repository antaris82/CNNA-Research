import Kinematics.CompatibilityImports
import Kinematics.Task10Hodge

/-!
# Task 29 — probe 5: how large is the `J² = −1` ambiguity really?  (issue E, entry O11)

Task 16 proved `Task16.sq_neg_one_underdetermined_on_bivectors`: the equation `J² = −1` has
at least two solutions on `Λ²𝒮`, the witnesses in the proof being `⋆` and `−⋆`.

Task 28 reassessed that obstruction as "WEAKENED (precisely delimited)" and added the
remark that "at that level the ambiguity is exactly the already-tracked orientation `Z₂`"
and that the obstruction "does not indicate an untracked degree of freedom".

The audit finds the *witnesses* claim correct and the *delimitation* claim unsupported: the
solution set of `J² = −1` on the six-dimensional bivector space is strictly larger than
`{⋆, −⋆}`.  This module exhibits a third solution, built in the intrinsic `zmap` coordinate
frame of Task 10, and proves it differs from both.  (No invariance requirement is imposed —
that is precisely the point: the cited theorem imposes none either.  Whether `±⋆` are the
only `G_L`-*invariant* complex structures is a different question, which the project has not
settled.)
-/

noncomputable section

namespace Task29

open Task9 Task10

/-! ## A third complex structure in the intrinsic bivector frame -/

/-- A block-diagonal complex structure in the six intrinsic coordinates, different from the
coordinate action `Task10.hodgeCoord` of `⋆`. -/
def altCoord (c : Fin 6 → ℝ) : Fin 6 → ℝ := ![-c 1, c 0, -c 3, c 2, -c 5, c 4]

@[simp] theorem altCoord_0 (c : Fin 6 → ℝ) : altCoord c 0 = -c 1 := rfl
@[simp] theorem altCoord_1 (c : Fin 6 → ℝ) : altCoord c 1 = c 0 := rfl
@[simp] theorem altCoord_2 (c : Fin 6 → ℝ) : altCoord c 2 = -c 3 := rfl
@[simp] theorem altCoord_3 (c : Fin 6 → ℝ) : altCoord c 3 = c 2 := rfl
@[simp] theorem altCoord_4 (c : Fin 6 → ℝ) : altCoord c 4 = -c 5 := rfl
@[simp] theorem altCoord_5 (c : Fin 6 → ℝ) : altCoord c 5 = c 4 := rfl

theorem altCoord_sq (c : Fin 6 → ℝ) : altCoord (altCoord c) = -c := by
  funext i
  fin_cases i <;> simp [altCoord]

/-- `altCoord` as a linear map. -/
def altCoordLin : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := altCoord
  map_add' u v := by funext i; fin_cases i <;> simp [altCoord] <;> ring
  map_smul' r u := by funext i; fin_cases i <;> simp [altCoord]

/-- The intrinsic coordinate frame of `Λ²𝒮` as a linear equivalence. -/
def zEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] (⋀[ℝ]^2 Spin) :=
  LinearEquiv.ofBijective zmap ⟨zmap_injective, zmap_surjective⟩

@[simp] theorem zEquiv_apply (c : Fin 6 → ℝ) : zEquiv c = zmap c := rfl

@[simp] theorem zEquiv_symm_zmap (c : Fin 6 → ℝ) : zEquiv.symm (zmap c) = c :=
  zEquiv.symm_apply_apply c

/-- The third complex structure on the bivector space. -/
def altJ : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) :=
  (zEquiv.toLinearMap.comp altCoordLin).comp zEquiv.symm.toLinearMap

@[simp] theorem altJ_zmap (c : Fin 6 → ℝ) : altJ (zmap c) = zmap (altCoord c) := by
  simp [altJ, altCoordLin]

theorem altJ_sq (z : ⋀[ℝ]^2 Spin) : altJ (altJ z) = -z := by
  obtain ⟨c, rfl⟩ := zmap_surjective z
  rw [altJ_zmap, altJ_zmap, altCoord_sq, map_neg]

private def e0 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

theorem altJ_ne_hodgeStar : altJ ≠ hodgeStar := by
  intro h
  have h1 : altJ (zmap e0) = hodgeStar (zmap e0) := by rw [h]
  rw [altJ_zmap, hodgeStar_zmap] at h1
  have h2 : altCoord e0 = hodgeCoord e0 := zmap_injective h1
  have := congrFun h2 1
  simp [altCoord, hodgeCoord, e0] at this

theorem altJ_ne_neg_hodgeStar : altJ ≠ -hodgeStar := by
  intro h
  have h1 : altJ (zmap e0) = (-hodgeStar) (zmap e0) := by rw [h]
  rw [altJ_zmap, LinearMap.neg_apply, hodgeStar_zmap, ← map_neg] at h1
  have h2 : altCoord e0 = -hodgeCoord e0 := zmap_injective h1
  have := congrFun h2 1
  simp [altCoord, hodgeCoord, e0] at this

/-- **Issue E / O11.**  The solution set of `J² = −1` on the intrinsic bivector space is
strictly larger than `{⋆, −⋆}`: there is a third solution.  Hence the equation-only
nonuniqueness recorded in Task 16 is *not* delimited by the tracked orientation `Z₂`; the
tracked `Z₂` is only the ambiguity of `⋆` itself, which is a different statement. -/
theorem task29_third_complex_structure :
    ∃ J : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin),
      (∀ z, J (J z) = -z) ∧ J ≠ hodgeStar ∧ J ≠ -hodgeStar :=
  ⟨altJ, altJ_sq, altJ_ne_hodgeStar, altJ_ne_neg_hodgeStar⟩

end Task29
