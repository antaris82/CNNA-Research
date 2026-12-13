import Kinematics.CompatibilityImports
import Kinematics.Task26GLorLieAlgebra
import Kinematics.Task27HodgeLieSectors

/-!
# Task 28 — probe 3: a canonical complex structure on `Lie(G_L)`

This probe combines two derivation paths that were previously separate:

* the **affine/group branch**: the intrinsic smooth Lie group `G_L` (Task 25) and its
  Lie algebra `Lie(G_L)` with the genuine Mathlib bracket, together with the Task-26
  equivalence `Lie(G_L) ≃_Lie 𝔤_B`;
* the **Hodge branch**: the intrinsic Hodge operator `⋆` on `Λ²𝒮` with `⋆² = -1`
  (Task 10) and the Task-27 centroid identities `⋆⁅x,y⁆ = ⁅⋆x,y⁆ = ⁅x,⋆y⁆`.

Chaining the Task-26 equivalence with the Task-11 Lie equivalence `Λ²𝒮 ≃_Lie 𝔤_B` gives a
Lie isomorphism `Lie(G_L) ≃_Lie Λ²𝒮` (`Task28.lieGLEquivBivector`), through which `⋆`
transports to an operator `Task28.hodgeLie` on `Lie(G_L)` satisfying

* `hodgeLie ∘ hodgeLie = -id` — a complex structure on `Lie(G_L)`;
* `hodgeLie ⁅v,w⁆ = ⁅hodgeLie v, w⁆ = ⁅v, hodgeLie w⁆` — the bracket is complex-bilinear
  for it.

So the Lie algebra of the intrinsically reconstructed Lorentz group carries a canonical
complex structure (canonical up to the single tracked discrete orientation choice, which
replaces `⋆` by `-⋆`).  Neither branch alone provides this: Task 26 produces the Lie algebra
but no complex structure, Task 27 produces the operator but on the bivector model only.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace Task28

open Task9 Task10 Task11 Task25

/-- **Chained equivalence.**  `Lie(G_L) ≃_Lie Λ²𝒮`, obtained from Task 26 (`Lie(G_L) ≃ 𝔤_B`)
and Task 11 (`Λ²𝒮 ≃ 𝔤_B`). -/
noncomputable def lieGLEquivBivector :
    GroupLieAlgebra IGL GLc ≃ₗ⁅ℝ⁆ (⋀[ℝ]^2 Spin) :=
  Task26.groupLieAlgebraEquiv_gBLie.trans Task11.bivectorLieEquiv.symm

/-- The same map read as a linear equivalence (used to access the additive/`ℝ`-linear
API without re-synthesizing class instances for `LieEquiv`). -/
noncomputable def lieGLLin : GroupLieAlgebra IGL GLc ≃ₗ[ℝ] (⋀[ℝ]^2 Spin) :=
  lieGLEquivBivector.toLinearEquiv

theorem lieGLLin_map_lie (v w : GroupLieAlgebra IGL GLc) :
    lieGLLin ⁅v, w⁆ = ⁅lieGLLin v, lieGLLin w⁆ :=
  lieGLEquivBivector.map_lie v w

theorem lieGLLin_symm_map_lie (a b : ⋀[ℝ]^2 Spin) :
    lieGLLin.symm ⁅a, b⁆ = ⁅lieGLLin.symm a, lieGLLin.symm b⁆ :=
  lieGLEquivBivector.symm.map_lie a b

/-- The Hodge operator transported to `Lie(G_L)`. -/
noncomputable def hodgeLie (v : GroupLieAlgebra IGL GLc) : GroupLieAlgebra IGL GLc :=
  lieGLLin.symm (hodgeStar (lieGLLin v))

@[simp] theorem lieGLLin_hodgeLie (v : GroupLieAlgebra IGL GLc) :
    lieGLLin (hodgeLie v) = hodgeStar (lieGLLin v) := by
  rw [hodgeLie, LinearEquiv.apply_symm_apply]

/-- **Probe 3a.**  `hodgeLie` is a complex structure on `Lie(G_L)`. -/
theorem hodgeLie_sq (v : GroupLieAlgebra IGL GLc) : hodgeLie (hodgeLie v) = -v := by
  rw [hodgeLie, lieGLLin_hodgeLie, hodgeStar_star, map_neg, LinearEquiv.symm_apply_apply]

/-- `hodgeLie` is additive. -/
theorem hodgeLie_add (v w : GroupLieAlgebra IGL GLc) :
    hodgeLie (v + w) = hodgeLie v + hodgeLie w := by
  rw [hodgeLie, hodgeLie, hodgeLie, map_add, map_add, map_add]

/-- `hodgeLie` is real-homogeneous. -/
theorem hodgeLie_smul (r : ℝ) (v : GroupLieAlgebra IGL GLc) :
    hodgeLie (r • v) = r • hodgeLie v := by
  rw [hodgeLie, hodgeLie, map_smul, map_smul, map_smul]

/-- **Probe 3b (left form).**  The transported Hodge operator lies in the centroid of the
bracket of `Lie(G_L)`. -/
theorem hodgeLie_lie_left (v w : GroupLieAlgebra IGL GLc) :
    hodgeLie ⁅v, w⁆ = ⁅hodgeLie v, w⁆ := by
  rw [hodgeLie, lieGLLin_map_lie, Task27.hodgeStar_lie_left, lieGLLin_symm_map_lie,
    ← hodgeLie, LinearEquiv.symm_apply_apply]

/-- **Probe 3b (right form).** -/
theorem hodgeLie_lie_right (v w : GroupLieAlgebra IGL GLc) :
    hodgeLie ⁅v, w⁆ = ⁅v, hodgeLie w⁆ := by
  rw [hodgeLie, lieGLLin_map_lie, Task27.hodgeStar_lie_right, lieGLLin_symm_map_lie,
    ← hodgeLie, LinearEquiv.symm_apply_apply]

/-- Packaged statement of probe 3: `Lie(G_L)` carries a canonical operator squaring to `-1`
whose bracket compatibility makes the bracket complex-bilinear. -/
theorem task28_lieGL_complex_structure :
    (∀ v : GroupLieAlgebra IGL GLc, hodgeLie (hodgeLie v) = -v) ∧
      (∀ v w : GroupLieAlgebra IGL GLc, hodgeLie ⁅v, w⁆ = ⁅hodgeLie v, w⁆) ∧
      (∀ v w : GroupLieAlgebra IGL GLc, hodgeLie ⁅v, w⁆ = ⁅v, hodgeLie w⁆) :=
  ⟨hodgeLie_sq, hodgeLie_lie_left, hodgeLie_lie_right⟩

end Task28
