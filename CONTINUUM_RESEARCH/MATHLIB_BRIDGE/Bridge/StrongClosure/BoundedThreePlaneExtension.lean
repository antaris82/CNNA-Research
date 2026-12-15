import Bridge.StrongClosure.BoundedWedgeExtension
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate BoundedThreePlaneExtension.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.BoundedThreePlaneExtension.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open InnerProductSpace NormedSpace

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem wedge_conjugation_semiconj (A : E →L[ℝ] E)
    (hA : A ∈ unitary (E →L[ℝ] E)) (u v : E) :
    SemiconjBy A (planeWedge u v) (planeWedge (A u) (A v)) := by
    ext x
    change A (planeWedge u v x) = planeWedge (A u) (A v) (A x)
    rw [planeWedge_apply, planeWedge_apply, map_sub, map_smul, map_smul,
        ContinuousLinearMap.inner_map_map_of_mem_unitary hA,
        ContinuousLinearMap.inner_map_map_of_mem_unitary hA]

theorem conjugate_expControlled (M : Submonoid (E →L[ℝ] E)) (A B X Y : E →L[ℝ] E)
    (ha : A ∈ M) (hb : B ∈ M) (hab : A * B = 1) (hs : SemiconjBy A X Y)
    (hX : ExpControlled M X) : ExpControlled M Y := by
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    intro t
    have hh := ((hs.smul_right t).exp_right).eq
    have eq : A * exp (t • X) * B = exp (t • Y) := by
        rw [hh, mul_assoc, hab, mul_one]
    rw [← eq]
    exact M.mul_mem (M.mul_mem ha (hX t)) hb

omit [CompleteSpace E] in
theorem quarterTurn_moves_root {u v : E} (hu : inner ℝ u u = 1) (huv : inner ℝ u v = 0) :
    planeAction u v ((Real.pi / 2 : ℝ) : Real.Angle) u = v := by
    have hvu : inner ℝ v u = 0 := (real_inner_comm u v).trans huv
    simp only [planeAction, Real.Angle.cos_coe, Real.Angle.sin_coe, Real.cos_pi_div_two,
        Real.sin_pi_div_two, hu, hvu]
    module

theorem control_third_wedge [Nontrivial E] (M : Submonoid (E →L[ℝ] E))
    {u v z : E} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (huz : inner ℝ u z = 0) (hvz : inner ℝ v z = 0)
    (h₁ : ExpControlled M (planeWedge u v)) (h₂ : ExpControlled M (planeWedge u z)) :
    ExpControlled M (planeWedge v z) := by
    let J := planeWedge u v
    let t := Real.pi / 2
    let A := exp (t • J)
    let B := exp ((-t) • J)
    let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    have ha : A ∈ M := h₁ t
    have hb : B ∈ M := h₁ (-t)
    have hab : A * B = 1 := by
        change exp (t • J) * exp ((-t) • J) = 1
        rw [neg_smul, ← exp_add_of_commute ((Commute.refl (t • J)).neg_right),
            add_neg_cancel, exp_zero]
    have hm : t • J ∈ skewAdjoint (E →L[ℝ] E) := by
        apply skewAdjoint.mem_iff.mpr
        rw [star_smul, star_trivial, planeWedge_skew, smul_neg]
    have hAu : A u = v := by
        change exp (t • planeWedge u v) u = v
        rw [exp_planeWedge_eq_planeActionOp hu hv huv, planeActionOp_apply]
        exact quarterTurn_moves_root hu huv
    have hAz : A z = z := by
        change exp (t • planeWedge u v) z = z
        rw [exp_planeWedge_eq_planeActionOp hu hv huv, planeActionOp_apply]
        exact planeAction_apply_of_orthogonal _ huz hvz
    have hs := wedge_conjugation_semiconj A (exp_mem_unitary_of_mem_skewAdjoint hm) u z
    rw [hAu, hAz] at hs
    exact conjugate_expControlled M A B _ _ ha hb hab hs h₂

theorem control_three_coordinate_wedges [Nontrivial E] (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E)))
    {u v w : E} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (huw : inner ℝ u w = 0)
    (h₁ : ExpControlled M (planeWedge u v)) (h₂ : ExpControlled M (planeWedge u w)) :
    let z := w - (inner ℝ v w) • v
    ExpControlled M (planeWedge u z) ∧ ExpControlled M (planeWedge v z) := by
    let z := w - (inner ℝ v w) • v
    have hz : ExpControlled M (planeWedge u z) := by
        apply expControlled_complement_wedge M hM _ _ _ h₂
        rw [planeWedge_smul_right]
        exact expControlled_smul h₁ _
    have huz : inner ℝ u z = 0 := by
        simp only [z, inner_sub_right, real_inner_smul_right, huw, huv, mul_zero, sub_zero]
    have hvz : inner ℝ v z = 0 := by
        simp only [z, inner_sub_right, real_inner_smul_right, hv, mul_one, sub_self]
    exact ⟨hz, control_third_wedge M hu hv huv huz hvz h₁ hz⟩

end CNNAComparison.PrimitiveClosure
