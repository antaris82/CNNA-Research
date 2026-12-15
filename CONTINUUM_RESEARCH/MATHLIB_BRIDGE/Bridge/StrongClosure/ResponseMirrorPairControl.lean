import Bridge.StrongClosure.PrimitiveFiniteFrames
import Bridge.StrongClosure.NativeOrbitWedgeDense
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate ResponseMirrorPairControl.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.ResponseMirrorPairControl.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless NormedSpace
open scoped InnerProductSpace

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]

omit [CompleteSpace E] [Nontrivial E] in
theorem normalMirror_unit {u : E} (hu : inner ℝ u u = 1) (x : E) :
    normalMirror u x = -unitLineMirror u x := by
    have hu' := (real_inner_self_eq_norm_sq u).symm.trans hu
    unfold normalMirror unitLineMirror
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    change -((2 : ℕ) • (inner ℝ u x / ‖u‖ ^ 2) • u - x) = _
    rw [hu', div_one, ← Nat.cast_smul_eq_nsmul ℝ (2 : ℕ)]
    change -((2 : ℝ) • (inner ℝ u x) • u - x) = _
    rw [smul_smul]

omit [CompleteSpace E] [Nontrivial E] in
theorem unitLineMirror_neg_arg (u x : E) :
    unitLineMirror u (-x) = -unitLineMirror u x := by
    rw [unitLineMirror, unitLineMirror, inner_neg_right]
    module

omit [CompleteSpace E] [Nontrivial E] in
theorem normalMirror_pair_action {u v : E} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (x : E) : (normalMirror v * normalMirror u) x = unitLineMirror v (unitLineMirror u x) := by
    change normalMirror v (normalMirror u x) = _
    rw [normalMirror_unit hu, normalMirror_unit hv, unitLineMirror_neg_arg, neg_neg]

omit [CompleteSpace E] [Nontrivial E] in
theorem reflection_same_subspace (K L : Submodule ℝ E)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : K = L) :
    K.reflection = L.reflection := by
    subst L
    rfl

omit [CompleteSpace E] [Nontrivial E] in
theorem normalMirror_scale {u : E} {r : ℝ} (hr : r ≠ 0) : normalMirror (r • u) = normalMirror u := by
    unfold normalMirror
    apply reflection_same_subspace
    exact congrArg (fun K : Submodule ℝ E => Kᗮ)
        (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hr) u)

omit [Nontrivial E] in
theorem normalMirror_unit_pair_control (M : Submonoid (E →L[ℝ] E))
    (hM : ∀ x y, ExpControlled M (planeWedge x y))
    {u w : E} (hu : inner ℝ u u = 1) (hw : inner ℝ w w = 1) :
    ((normalMirror w * normalMirror u : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) ∈ M := by
    have hun : ‖u‖ = 1 := by
        have h := (real_inner_self_eq_norm_sq u).symm.trans hu
        nlinarith [norm_nonneg u]
    have hwn : ‖w‖ = 1 := by
        have h := (real_inner_self_eq_norm_sq w).symm.trans hw
        nlinarith [norm_nonneg w]
    have hab := abs_real_inner_le_norm u w
    rw [hun,hwn,mul_one] at hab
    obtain ⟨hl,hh⟩ := abs_le.mp hab
    by_cases hplus : inner ℝ u w = 1
    · have h := unit_eq_of_inner_one hu hw hplus
      rw [← h]
      change (((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ u)ᗮ.reflection : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) ∈ M
      rw [Submodule.reflection_mul_reflection]
      exact M.one_mem
    by_cases hminus : inner ℝ u w = -1
    · have hv : inner ℝ (-w) (-w) = 1 := by rw [inner_neg_left, inner_neg_right, neg_neg, hw]
      have h' : inner ℝ u (-w) = 1 := by rw [inner_neg_right, hminus, neg_neg]
      have h := unit_eq_of_inner_one hu hv h'
      have hn : w = (-1 : ℝ) • u := by rw [neg_one_smul, h, neg_neg]
      rw [hn, normalMirror_scale (by norm_num : (-1 : ℝ) ≠ 0)]
      change (((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ u)ᗮ.reflection : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) ∈ M
      rw [Submodule.reflection_mul_reflection]
      exact M.one_mem
    obtain ⟨v,t,hv,huv,_,hvw⟩ := realize_overlap_as_oriented_plane hu hw
        (lt_of_le_of_ne hl (Ne.symm hminus)) (lt_of_le_of_ne hh hplus)
    have he : ((normalMirror w * normalMirror u : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) =
        exp ((2 * t : ℝ) • planeWedge u v) := by
      rw [exp_planeWedge_eq_planeActionOp hu hv huv]
      ext x
      rw [planeActionOp_apply]
      change (normalMirror w * normalMirror u) x = _
      rw [normalMirror_pair_action hu hw, hvw, unitLineMirror_pair_eq_planeAction hu huv]
    rw [he]
    exact hM u v (2*t)

omit [Nontrivial E] in
theorem normalMirror_arbitrary_pair_control (M : Submonoid (E →L[ℝ] E))
    (hM : ∀ x y, ExpControlled M (planeWedge x y))
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((normalMirror y * normalMirror x : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) ∈ M := by
    let a := ‖x‖⁻¹
    let b := ‖y‖⁻¹
    have ha : a ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
    have hb : b ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hy)
    have hunit (z : E) (hz : z ≠ 0) : inner ℝ (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_pow]
    have h := normalMirror_unit_pair_control M hM (hunit x hx) (hunit y hy)
    change ((normalMirror (b • y) * normalMirror (a • x) : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E) ∈ M at h
    rwa [normalMirror_scale ha, normalMirror_scale hb] at h

end CNNAComparison.PrimitiveClosure
