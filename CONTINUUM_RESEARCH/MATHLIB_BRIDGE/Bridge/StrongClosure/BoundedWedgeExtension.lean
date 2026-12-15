import Bridge.StrongClosure.PrimitivePlaneExponential
import Bridge.StrongClosure.BoundedPlaneTrotter
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Basic
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate BoundedWedgeExtension.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.BoundedWedgeExtension.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open InnerProductSpace NormedSpace

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem planeWedge_sub_right (u v w : E) :
    planeWedge u (v - w) = planeWedge u v - planeWedge u w := by
    ext x
    simp only [sub_apply, planeWedge_apply, inner_sub_left]
    module

theorem planeWedge_smul_right (u v : E) (r : ℝ) :
    planeWedge u (r • v) = r • planeWedge u v := by
    ext x
    simp only [smul_apply, planeWedge_apply, real_inner_smul_left]
    module

variable [CompleteSpace E]

theorem planeWedge_skew (u v : E) : star (planeWedge u v) = -planeWedge u v := by
    rw [ContinuousLinearMap.star_eq_adjoint, planeWedge, map_sub,
        adjoint_rankOne, adjoint_rankOne, neg_sub]

theorem skew_exp_norm_le_one [Nontrivial E] {X : E →L[ℝ] E} (hX : star X = -X) :
    ‖exp X‖ ≤ 1 := by
    have hm : X ∈ skewAdjoint (E →L[ℝ] E) := (skewAdjoint.mem_iff (x := X)).mpr hX
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    have hu := exp_mem_unitary_of_mem_skewAdjoint hm
    exact (CStarRing.norm_coe_unitary ⟨exp X, hu⟩).le

def ExpControlled (M : Submonoid (E →L[ℝ] E)) (X : E →L[ℝ] E) : Prop :=
    ∀ t : ℝ, exp (t • X) ∈ M

omit [CompleteSpace E] in
theorem expControlled_smul {M : Submonoid (E →L[ℝ] E)} {X : E →L[ℝ] E}
    (hX : ExpControlled M X) (r : ℝ) : ExpControlled M (r • X) := by
    intro t
    rw [smul_smul]
    exact hX (t * r)

theorem expControlled_sub [Nontrivial E] (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E))) {X Y : E →L[ℝ] E}
    (hsX : star X = -X) (hsY : star Y = -Y)
    (hX : ExpControlled M X) (hY : ExpControlled M Y) : ExpControlled M (X - Y) := by
    have h₁ (z : ℝ) : star (z • X) = -(z • X) := by
        rw [star_smul, star_trivial, hsX, smul_neg]
    have h₂ (z : ℝ) : star (z • Y) = -(z • Y) := by
        rw [star_smul, star_trivial, hsY, smul_neg]
    intro t
    rw [smul_sub, sub_eq_add_neg, ← neg_smul]
    refine closed_submonoid_trotter M hM _ _ (fun s => ?_) (fun s => ?_)
        (fun s => ?_) (fun s => ?_) (fun s => ?_)
    · rw [smul_smul]; exact hX _
    · rw [smul_smul]; exact hY _
    · rw [smul_smul]; exact skew_exp_norm_le_one (h₁ _)
    · rw [smul_smul]; exact skew_exp_norm_le_one (h₂ _)
    · rw [smul_add, smul_smul, smul_smul]
      apply skew_exp_norm_le_one
      rw [star_add, h₁, h₂, neg_add]

theorem expControlled_complement_wedge [Nontrivial E] (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E))) (u v w : E)
    (hv : ExpControlled M (planeWedge u v)) (hw : ExpControlled M (planeWedge u w)) :
    ExpControlled M (planeWedge u (v - w)) := by
    rw [planeWedge_sub_right]
    exact expControlled_sub M hM (planeWedge_skew _ _) (planeWedge_skew _ _) hv hw

end CNNAComparison.PrimitiveClosure
