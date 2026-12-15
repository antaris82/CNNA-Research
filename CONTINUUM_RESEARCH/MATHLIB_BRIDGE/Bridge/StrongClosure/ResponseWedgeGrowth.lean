import Bridge.StrongClosure.PrimitiveThreeGeneratorSpan
import Bridge.StrongClosure.BoundedThreePlaneExtension
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate ResponseWedgeGrowth.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.ResponseWedgeGrowth.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open NormedSpace
open scoped InnerProductSpace

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem wedge_skew_swap (x y : E) : planeWedge y x = -planeWedge x y := by
    unfold planeWedge
    rw [neg_sub]

theorem wedge_add_right (x y z : E) :
    planeWedge x (y + z) = planeWedge x y + planeWedge x z := by
    ext a
    simp only [add_apply, planeWedge_apply, inner_add_left]
    module

theorem wedge_add_left (x y z : E) :
    planeWedge (x + y) z = planeWedge x z + planeWedge y z := by
    ext a
    simp only [add_apply, planeWedge_apply, inner_add_left]
    module

theorem wedge_smul_left (r : ℝ) (x y : E) :
    planeWedge (r • x) y = r • planeWedge x y := by
    ext a
    simp only [smul_apply, planeWedge_apply, real_inner_smul_left]
    module

theorem wedge_self (x : E) : planeWedge x x = 0 := by
    unfold planeWedge
    exact sub_self _

variable [CompleteSpace E] [Nontrivial E]

def SubspaceWedges (M : Submonoid (E →L[ℝ] E)) (S : Submodule ℝ E) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, ExpControlled M (planeWedge x y)

theorem control_one_cross_direction (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E))) (S : Submodule ℝ E)
    {a z : E} (ha : a ∈ S) (hua : inner ℝ a a = 1) (hz : z ∈ Sᗮ)
    (hS : SubspaceWedges M S) (haz : ExpControlled M (planeWedge a z))
    (x : E) (hx : x ∈ S) : ExpControlled M (planeWedge x z) := by
    let d := inner ℝ a x
    let y := x - d • a
    have hy : y ∈ S := S.sub_mem hx (S.smul_mem d ha)
    have hdecomp : x = d • a + y := by
        dsimp only [y]
        abel
    have horth : inner ℝ a y = 0 := by
        change inner ℝ a (x - d • a) = 0
        rw [inner_sub_right, real_inner_smul_right, hua, mul_one]
        exact sub_self _
    have had : ExpControlled M (planeWedge (d • a) z) := by
        rw [wedge_smul_left]
        exact expControlled_smul haz d
    by_cases h0 : y = 0
    · rwa [hdecomp, h0, add_zero]
    · let q := ‖y‖⁻¹
      let v := q • y
      have hv : v ∈ S := S.smul_mem q hy
      have hav : inner ℝ a v = 0 := by
          change inner ℝ a (q • y) = 0
          rw [real_inner_smul_right, horth, mul_zero]
      have hvnorm : ‖v‖ = 1 := by
          change ‖q • y‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
      have huv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hvnorm, one_pow]
      have hcv := control_third_wedge M hua huv hav (hz a ha) (hz v hv) (hS a ha v hv) haz
      have hve : y = ‖y‖ • v := by
          change y = ‖y‖ • q • y
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
      have hyz : ExpControlled M (planeWedge y z) := by
          rw [hve, wedge_smul_left]
          exact expControlled_smul hcv ‖y‖
      rw [hdecomp, wedge_add_left]
      exact expControlled_add M hM (planeWedge_skew _ _) (planeWedge_skew _ _) had hyz

theorem controls_adjoin_orthogonal (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E))) (S : Submodule ℝ E)
    {a z : E} (ha : a ∈ S) (hua : inner ℝ a a = 1) (hz : z ∈ Sᗮ)
    (hS : SubspaceWedges M S) (haz : ExpControlled M (planeWedge a z)) :
    SubspaceWedges M (S ⊔ ℝ ∙ z) := by
    intro x hx y hy
    obtain ⟨x₀,hx₀,x₁,hx₁,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y₀,hy₀,y₁,hy₁,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    have hxz := control_one_cross_direction M hM S ha hua hz hS haz x₀ hx₀
    have hyz := control_one_cross_direction M hM S ha hua hz hS haz y₀ hy₀
    rw [wedge_add_left, wedge_add_right, wedge_add_right, planeWedge_smul_right x₀,
        wedge_smul_left c z y₀, wedge_smul_left c z (d • z), planeWedge_smul_right z, wedge_self,
        smul_zero, smul_zero, add_zero, wedge_skew_swap y₀ z, smul_neg, ← neg_smul]
    have a1 := expControlled_smul hxz d
    have a2 := expControlled_smul hyz (-c)
    have hs (r : ℝ) (u v : E) : star (r • planeWedge u v) = -(r • planeWedge u v) := by
        rw [star_smul, star_trivial, planeWedge_skew, smul_neg]
    apply expControlled_add M hM _ (hs (-c) y₀ z) _ a2
    · rw [star_add, planeWedge_skew, hs, neg_add]
    · exact expControlled_add M hM (planeWedge_skew _ _) (hs d x₀ z) (hS x₀ hx₀ y₀ hy₀) a1

theorem controls_adjoin_coupled (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E))) (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] {a b : E} (ha : a ∈ S) (hua : inner ℝ a a = 1)
    (hS : SubspaceWedges M S) (hab : ExpControlled M (planeWedge a b)) :
    SubspaceWedges M (S ⊔ ℝ ∙ b) := by
    let p : E := S.starProjection b
    let z := b-p
    have hp : p ∈ S := S.starProjection_apply_mem b
    have hz : z ∈ Sᗮ := S.sub_starProjection_mem_orthogonal b
    have haz : ExpControlled M (planeWedge a z) := expControlled_complement_wedge M hM _ _ _ hab
        (hS a ha p hp)
    have H := controls_adjoin_orthogonal M hM S ha hua hz hS haz
    have hle : S ⊔ ℝ ∙ b ≤ S ⊔ ℝ ∙ z := by
        apply sup_le le_sup_left
        apply (Submodule.span_singleton_le_iff_mem b _).mpr
        have h : p+z=b := add_sub_cancel p b
        rw [← h]
        exact Submodule.add_mem_sup hp (Submodule.mem_span_singleton_self z)
    intro x hx y hy
    exact H x (hle hx) y (hle hy)

end CNNAComparison.PrimitiveClosure
