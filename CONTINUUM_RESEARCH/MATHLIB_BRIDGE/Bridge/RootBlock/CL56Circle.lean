import Bridge.StrongClosure.BoundedWedgeExtension
-- CL-56 (claim 37eac0dc52eb472bb27186616daf6867): accepted candidate file candidates/CL-56/37eac0dc52eb472bb27186616daf6867/CL56Circle.lean, body verbatim; integrated as comparison module Bridge.RootBlock.CL56Circle.
-- No import line was renamed; all other lines are unchanged.

open InnerProductSpace NormedSpace CNNAComparison.PrimitiveClosure

namespace CL56Closure

theorem dense_small_overlap_powers {t : ℝ} (q : ℚ)
    (hq : Real.cos t = (q : ℝ)) (hl : -(1/2 : ℝ) < Real.cos t)
    (hh : Real.cos t < 0) :
    DenseRange (fun n : ℤ => n • ((2 * t : ℝ) : Real.Angle)) := by
    change DenseRange (fun n : ℤ => n • ((2 * t : ℝ) : AddCircle (2 * Real.pi)))
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    by_contra hn
    obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hn
    have ht : t = (r : ℝ) * Real.pi := (div_eq_iff Real.pi_ne_zero).mp hr
    have h := niven ⟨r, ht⟩ ⟨q, hq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h <;> linarith

theorem small_overlap_circle_of_closed
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    {f : Real.Angle → X} (hf : Continuous f) {t : ℝ} (q : ℚ)
    (hq : Real.cos t = (q : ℝ)) (hl : -(1/2 : ℝ) < Real.cos t)
    (hh : Real.cos t < 0)
    (hword : ∀ n : ℤ, f (n • ((2 * t : ℝ) : Real.Angle)) ∈ K) :
    ∀ a : Real.Angle, f a ∈ K := by
    intro a
    have hr : Set.range (fun n : ℤ => n • ((2 * t : ℝ) : Real.Angle)) ⊆ f ⁻¹' K := by
        rintro _ ⟨n, rfl⟩
        exact hword n
    exact closure_minimal hr (hK.preimage hf) (dense_small_overlap_powers q hq hl hh a)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def lineMirror (u : E) : E ≃ₗᵢ[ℝ] E :=
    (ℝ ∙ u).reflection

omit [CompleteSpace E] in
theorem lineMirror_apply {u : E} (hu : inner ℝ u u = 1) (x : E) :
    lineMirror u x = unitLineMirror u x := by
    unfold lineMirror unitLineMirror
    rw [Submodule.reflection_singleton_apply, ← Nat.cast_smul_eq_nsmul ℝ (2 : ℕ)]
    have he := (real_inner_self_eq_norm_sq u).symm.trans hu
    change (2 : ℝ) • (inner ℝ u x / ‖u‖ ^ 2) • u - x = _
    rw [he, div_one, smul_smul]

omit [CompleteSpace E] in
theorem lineMirror_product_eq_plane {u v w : E} (hu : inner ℝ u u = 1)
    (hw : inner ℝ w w = 1) (huv : inner ℝ u v = 0)
    (t : ℝ) (hwv : w = Real.cos t • u + Real.sin t • v) :
    ((lineMirror w * lineMirror u : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) =
        planeActionOp u v ((2 * t : ℝ) : Real.Angle) := by
    ext x
    rw [planeActionOp_apply]
    change lineMirror w (lineMirror u x) = _
    rw [lineMirror_apply hw, lineMirror_apply hu, hwv, unitLineMirror_pair_eq_planeAction hu huv]

theorem ordered_pair_wedge_control
    (M : Submonoid (E →L[ℝ] E)) (hM : IsClosed (M : Set (E →L[ℝ] E)))
    {u w : E} (hu : inner ℝ u u = 1) (hw : inner ℝ w w = 1)
    (q : ℚ) (hq : inner ℝ u w = (q : ℝ))
    (hl : -(1/2 : ℝ) < inner ℝ u w) (hh : inner ℝ u w < 0)
    (hword : ∀ n : ℤ, (((lineMirror w * lineMirror u) ^ n : E ≃ₗᵢ[ℝ] E) :
        E →L[ℝ] E) ∈ M) :
    ExpControlled M (planeWedge u w) := by
    obtain ⟨v,t,hv,huv,hc,hwv⟩ := realize_overlap_as_oriented_plane hu hw
        (by linarith) (by linarith)
    have hrot := lineMirror_product_eq_plane hu hw huv t hwv
    let F : (E ≃ₗᵢ[ℝ] E) →* Equiv.Perm E := {
        toFun := fun g => g.toEquiv
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hperm : planePermutation u v hu hv huv ((2 * t : ℝ) : Real.Angle) =
        F (lineMirror w * lineMirror u) := by
        ext x
        change planeAction u v ((2 * t : ℝ) : Real.Angle) x = _
        rw [← planeActionOp_apply, ← hrot]
        rfl
    have hall : ∀ a : Real.Angle, planeActionOp u v a ∈ M := by
        apply small_overlap_circle_of_closed hM (planeActionOp_continuous u v) q
            (hc.trans hq) (hc.symm ▸ hl) (hc.symm ▸ hh)
        intro n
        have he : planeActionOp u v (n • ((2 * t : ℝ) : Real.Angle)) =
            (((lineMirror w * lineMirror u)^n : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) := by
            ext x
            rw [planeActionOp_apply]
            change planePermutation u v hu hv huv (n • ((2 * t : ℝ) : Real.Angle)) x = _
            rw [planePermutation_zsmul, hperm, ← map_zpow]
            rfl
        rw [he]
        exact hword n
    have huv' : ExpControlled M (planeWedge u v) := by
        intro s
        rw [exp_planeWedge_eq_planeActionOp hu hv huv]
        exact hall s
    have hW : planeWedge u w = Real.sin t • planeWedge u v := by
        ext x
        rw [hwv]
        simp only [smul_apply,planeWedge_apply,inner_add_left,real_inner_smul_left]
        module
    rw [hW]
    exact expControlled_smul huv' _

end CL56Closure
