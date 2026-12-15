import Bridge.StrongClosure.PrimitiveThreeModeSeed
import Bridge.StrongClosure.PrimitiveControlClosure
import Bridge.StrongClosure.BoundedThreePlaneExtension
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveActualThreePlane.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveActualThreePlane.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "e" => fun o => p3daBinaryMode o []
local notation "b₀" => TreeN.zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {o : N} (ρ : CompatibleWords E o)

theorem ternary_residual_exponential_control (hd : DenseRange ρ.embed)
    (c : Child (r248Arity b₀)) :
    ∃ (v : E) (r : ℝ), r ≠ 0 ∧ inner ℝ v v = 1 ∧ inner ℝ (ρ.embed (e o)) v = 0 ∧
        ternaryResidual ρ c = r • v ∧
        ExpControlled (primitiveControlClosure ρ) (planeWedge (ρ.embed (e o)) v) := by
    let u := ρ.embed (e o)
    have hc : inner ℝ u (ρ.generator (ternaryChildCut o c) u) = -(3/4 : ℝ) := by
        dsimp only [u]
        rw [ρ.embed_generator, ρ.embed_pair, ternary_reflected_overlap]
    obtain ⟨v, hnv, huv, ⟨t, hcoord⟩, hC⟩ :=
        native_cut_exponential_control ρ hd (ternaryChildCut o c)
            (by rw [hc]; norm_num) (by rw [hc]; norm_num)
    have hb := congrArg (inner ℝ (ρ.embed (e o))) hcoord
    change inner ℝ (ρ.embed (e o)) (ρ.generator (ternaryChildCut o c) (ρ.embed (e o))) = -(3/4 : ℝ) at hc
    simp only [inner_add_right, real_inner_smul_right, ρ.seed_unit, huv,
        mul_one, mul_zero, add_zero, hc] at hb
    have hs : Real.sin t ≠ 0 := by
        intro h
        have hsq := Real.cos_sq_add_sin_sq t
        rw [← hb, h] at hsq
        norm_num at hsq
    rw [reflected_seed_eq ρ hd c, ← hb] at hcoord
    have hsvec := add_left_cancel hcoord
    refine ⟨v, Real.sin t / 2, div_ne_zero hs (by norm_num), hnv, huv, ?_, hC⟩
    calc
        ternaryResidual ρ c = (1/2 : ℝ) • ((2 : ℝ) • ternaryResidual ρ c) := by
            rw [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul]
        _ = _ := by
            rw [hsvec, smul_smul]
            ring_nf

theorem actual_ternary_three_coordinate_controls [Nontrivial E] (hd : DenseRange ρ.embed) :
    ∃ (v z : E), inner ℝ v v = 1 ∧ inner ℝ z z = 1 ∧
        inner ℝ (ρ.embed (e o)) v = 0 ∧ inner ℝ (ρ.embed (e o)) z = 0 ∧ inner ℝ v z = 0 ∧
        ExpControlled (primitiveControlClosure ρ) (planeWedge (ρ.embed (e o)) v) ∧
        ExpControlled (primitiveControlClosure ρ) (planeWedge (ρ.embed (e o)) z) ∧
        ExpControlled (primitiveControlClosure ρ) (planeWedge v z) := by
    let u := ρ.embed (e o)
    obtain ⟨v, a, ha, hv, huv, h₀, hC₀⟩ := ternary_residual_exponential_control ρ hd c₀
    obtain ⟨w, b, _, _, huw, h₁, hC₁⟩ := ternary_residual_exponential_control ρ hd c₁
    let c := inner ℝ v w
    let z := w - c • v
    have hz : z ≠ 0 := by
        intro hz
        have h := sub_eq_zero.mp hz
        have hn : (-(b * c)) • ternaryResidual ρ c₀ + a • ternaryResidual ρ c₁ = 0 := by
            rw [h₀, h₁, h]
            module
        exact ha (residual_non_dependent ρ (-(b * c)) a hn).2
    have huz : inner ℝ u z = 0 := by
        change inner ℝ (ρ.embed (e o)) z = 0
        simp only [z, inner_sub_right, real_inner_smul_right, huw, huv, mul_zero, sub_zero]
    have hvz : inner ℝ v z = 0 := by
        simp only [z, c, inner_sub_right, real_inner_smul_right, hv, mul_one, sub_self]
    obtain ⟨hC₂, hC₃⟩ := control_three_coordinate_wedges (primitiveControlClosure ρ)
        (primitiveControlClosure_closed ρ) ρ.seed_unit hv huv huw hC₀ hC₁
    let d := ‖z‖⁻¹
    have hdpos : 0 ≤ d := inv_nonneg.mpr (norm_nonneg _)
    have hdunit : ‖d • z‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdpos]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
    refine ⟨v, d • z, hv, ?_, huv, ?_, ?_, hC₀, ?_, ?_⟩
    · rw [real_inner_self_eq_norm_sq, hdunit, one_pow]
    · change inner ℝ u (d • z) = 0
      rw [real_inner_smul_right, huz, mul_zero]
    · simp only [real_inner_smul_right, hvz, mul_zero]
    · rw [planeWedge_smul_right]
      exact expControlled_smul hC₂ d
    · rw [planeWedge_smul_right]
      exact expControlled_smul hC₃ d

end CNNAComparison.PrimitiveClosure
