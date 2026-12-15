import Bridge.StrongClosure.PrimitiveCircleDensity
import Bridge.StrongClosure.PrimitivePlaneAction
import Mathlib.GroupTheory.Perm.Basic
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitivePlaneClosure.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitivePlaneClosure.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def planePermutation (u v : E)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (t : Real.Angle) : Equiv.Perm E where
    toFun := planeAction u v t
    invFun := planeAction u v (-t)
    left_inv x := by rw [← planeAction_add hu hv huv, neg_add_cancel, planeAction_zero]
    right_inv x := by rw [← planeAction_add hu hv huv, add_neg_cancel, planeAction_zero]

noncomputable def planeCircleHom (u v : E)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    Real.Angle →+ Additive (Equiv.Perm E) where
    toFun t := Additive.ofMul (planePermutation u v hu hv huv t)
    map_zero' := by
        change planePermutation u v hu hv huv 0 = 1
        ext x
        exact planeAction_zero x
    map_add' s t := by
        change planePermutation u v hu hv huv (s + t) =
            planePermutation u v hu hv huv s * planePermutation u v hu hv huv t
        ext x
        exact planeAction_add hu hv huv s t x

theorem planePermutation_zsmul {u v : E}
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (t : Real.Angle) (n : ℤ) :
    planePermutation u v hu hv huv (n • t) = planePermutation u v hu hv huv t ^ n := by
    exact (planeCircleHom u v hu hv huv).map_zsmul n t

theorem plane_permutations_in_closure {u v : E}
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    {G : Subgroup (Equiv.Perm E)} {t : ℝ} (q : ℚ)
    (hq : Real.cos t = (q : ℝ)) (hl : -1 < Real.cos t) (ht : Real.cos t < -(1/2 : ℝ))
    (hword : planePermutation u v hu hv huv ((2 * t : ℝ) : Real.Angle) ∈ G) :
    ∀ a : Real.Angle, planeAction u v a ∈ closure (Set.range (fun g : G => (g.1 : E → E))) := by
    apply primitive_angle_circle_of_closed isClosed_closure (planeAction_continuous u v) q hq hl ht
    intro n
    apply subset_closure
    refine ⟨⟨planePermutation u v hu hv huv (n • ((2 * t : ℝ) : Real.Angle)), ?_⟩, rfl⟩
    rw [planePermutation_zsmul]
    exact G.zpow_mem hword n

theorem realize_overlap_as_oriented_plane {u w : E}
    (hu : inner ℝ u u = 1) (hw : inner ℝ w w = 1)
    (hl : -1 < inner ℝ u w) (hh : inner ℝ u w < 1) :
    ∃ (v : E) (t : ℝ), inner ℝ v v = 1 ∧ inner ℝ u v = 0 ∧
        Real.cos t = inner ℝ u w ∧ w = Real.cos t • u + Real.sin t • v := by
    let c := inner ℝ u w
    let t := Real.arccos c
    let s := Real.sin t
    let r := w - c • u
    have hc : Real.cos t = c := Real.cos_arccos hl.le hh.le
    have hs : s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hh)
        (Real.arccos_lt_pi.mpr hl)).ne'
    have hsq : c ^ 2 + s ^ 2 = 1 := by
        change c ^ 2 + Real.sin t ^ 2 = 1
        rw [← hc]
        exact Real.cos_sq_add_sin_sq t
    have hru : inner ℝ u r = 0 := by
        simp only [r, inner_sub_right, real_inner_smul_right, hu, mul_one, c, sub_self]
    have hrr : inner ℝ r r = s ^ 2 := by
        simp only [r, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, hu, hw, mul_one, real_inner_comm u w]
        change 1 - c * c - (c * c - c * c) = s ^ 2
        nlinarith
    refine ⟨s⁻¹ • r, t, ?_, ?_, hc, ?_⟩
    · simp only [real_inner_smul_left, real_inner_smul_right, hrr]
      field_simp
    · simp only [real_inner_smul_right, hru, mul_zero]
    · rw [← smul_assoc, show s • (s⁻¹ : ℝ) = 1 by
            change s * s⁻¹ = 1
            exact mul_inv_cancel₀ hs, one_smul, hc]
      change w = c • u + (w - c • u)
      abel

theorem supported_circle_of_two_word_mirrors
    {u w : E} (hu : inner ℝ u u = 1) (hw : inner ℝ w w = 1)
    (q : ℚ) (hq : inner ℝ u w = (q : ℝ)) (hl : -1 < inner ℝ u w)
    (hh : inner ℝ u w < -(1/2 : ℝ)) (G : Subgroup (Equiv.Perm E))
    {A B : Equiv.Perm E} (hA : A ∈ G) (hB : B ∈ G)
    (hAu : ∀ x, A x = unitLineMirror u x)
    (hBw : ∀ x, B x = unitLineMirror w x) :
    ∃ v, inner ℝ v v = 1 ∧ inner ℝ u v = 0 ∧
        (∃ t : ℝ, w = Real.cos t • u + Real.sin t • v) ∧
        (∀ a : Real.Angle, planeAction u v a ∈
            closure (Set.range (fun g : G => (g.1 : E → E)))) := by
    obtain ⟨v, t, hv, huv, hc, hwv⟩ :=
        realize_overlap_as_oriented_plane hu hw hl (by linarith)
    refine ⟨v, hv, huv, ⟨t, hwv⟩, plane_permutations_in_closure hu hv huv q
        (hc.trans hq) (hc.symm ▸ hl) (hc.symm ▸ hh) ?_⟩
    have heq : planePermutation u v hu hv huv ((2 * t : ℝ) : Real.Angle) = B * A := by
        ext x
        change planeAction u v ((2 * t : ℝ) : Real.Angle) x = B (A x)
        rw [hBw, hAu, hwv, unitLineMirror_pair_eq_planeAction hu huv]
    exact heq ▸ G.mul_mem hB hA

end CNNAComparison.PrimitiveClosure
