import Bridge.InvariantState.OmegaEscapingEdges
-- CL-23a (claim 542fa4c4a887453db87989c524e01e7b): accepted candidate file candidates/CL-23a/542fa4c4a887453db87989c524e01e7b/OmegaInvariantState.lean, body verbatim; integrated as comparison module Bridge.InvariantState.OmegaInvariantState.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open Filter LocalStar LocalStar.Rootless Energy
open scoped Topology InnerProductSpace

namespace CNNAComparison
noncomputable section

local notation "W" => OmegaComplexHilbert
local notation "D" => W →L[ℂ] W
local notation "A" => OmegaHaarAnchorIndex
local notation "E" => OmegaRealEdge
local notation "ε" => omegaComplexEdgeBasis

def omegaComplexReflection (p : OmegaNode TreeN.zero) (a : A) : D :=
    (2 : ℂ) • omegaComplexSector p a - 1

theorem omega_complex_reflection_native (p : OmegaNode TreeN.zero) (a : A) :
    omegaComplexResponseEval p (r186ReflectionExpr a) = omegaComplexReflection p a := by
    change (realValue omegaRealTwo : ℂ) • omegaComplexSector p a +
      (realValue (-𝟙) : ℂ) • (1 : D) = _
    rw [omegaRealTwo, real_add, real_neg, real_one, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one, one_add_one_eq_two]
    change (2 : ℂ) • omegaComplexSector p a + (-(1 : ℂ)) • (1 : D) = _
    rw [neg_smul (1 : ℂ) (1 : D), one_smul, omegaComplexReflection, sub_eq_add_neg]

theorem omega_complex_reflection_star (p : OmegaNode TreeN.zero) (a : A) :
    star (omegaComplexReflection p a) = omegaComplexReflection p a := by
    unfold omegaComplexReflection
    rw [star_sub ((2 : ℂ) • omegaComplexSector p a) (1 : D),
      star_smul (2 : ℂ) (omegaComplexSector p a), omega_complex_sector_adjoint, star_one, star_ofNat]

theorem omega_complex_reflection_involutive (p : OmegaNode TreeN.zero) (a : A) :
    omegaComplexReflection p a * omegaComplexReflection p a = 1 := by
    let P := omegaComplexSector p a
    have hh : P * P = P := omega_complex_sector_nested_down p a a (omegaHaarAnchorLE_refl a)
    change ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1
    rw [sub_mul, mul_sub, one_mul, mul_one, Algebra.smul_mul_assoc (2 : ℂ) P ((2 : ℂ) • P),
      Algebra.mul_smul_comm (2 : ℂ) P P, hh]
    module

theorem omega_edge_basis_weakly_null (x : W) :
    Tendsto (fun e : E => ⟪ε e, x⟫_ℂ) cofinite (𝓝 0) := by
    have hs := ((lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)).tendsto_cofinite_zero
    have hn : Tendsto (fun e : E => ‖x e‖ ^ (2 : ℕ)) cofinite (𝓝 0) := by
      rw [ENNReal.toReal_ofNat] at hs
      simpa only [← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast] using hs
    have hr := Real.continuous_sqrt.continuousAt.tendsto.comp hn
    rw [Real.sqrt_zero] at hr
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine hr.congr' (Eventually.of_forall (fun e => ?_))
    change √(‖x e‖ ^ (2 : ℕ)) = ‖⟪ε e,x⟫_ℂ‖
    rw [Real.sqrt_sq (norm_nonneg _), ← HilbertBasis.repr_apply_apply]
    rfl

private theorem basis_mem_closedBall (e : E) : ε e ∈ Metric.closedBall (0 : W) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, omegaComplexEdgeBasis.orthonormal.norm_eq_one]

private theorem ultrafilter_compact_limit {X Y : Type*} [TopologicalSpace Y]
    (F : Ultrafilter X) (f : X → Y) {K : Set Y} (hK : IsCompact K)
    (hf : ∀ᶠ i in (F : Filter X), f i ∈ K) :
    ∃ x ∈ K, Tendsto f (F : Filter X) (𝓝 x) := by
    have hm : K ∈ F.map f := Ultrafilter.mem_map.mpr hf
    obtain ⟨x,hx,ht⟩ := hK.ultrafilter_le_nhds' (F.map f) hm
    exact ⟨x,hx,by rw [Ultrafilter.coe_map] at ht; exact ht⟩

theorem omega_compact_escape_strong_zero (p : OmegaNode TreeN.zero) (T : D)
    (hT : IsCompactOperator (T : W → W)) :
    Tendsto (fun e : E => T (ε e)) (omegaEscapeFilter p : Filter E) (𝓝 0) := by
    obtain ⟨K,hK,hTK⟩ := (isCompactOperator_iff_image_closedBall_subset_compact
      T.toLinearMap (by norm_num : 0 < (1 : ℝ))).mp hT
    obtain ⟨y,_,hy⟩ := ultrafilter_compact_limit (omegaEscapeFilter p) (fun e => T (ε e)) hK
      (Eventually.of_forall (fun e => hTK ⟨ε e,basis_mem_closedBall e,rfl⟩))
    have hz : y = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      have h₁ : Tendsto (fun e : E => ⟪T (ε e),y⟫_ℂ) (omegaEscapeFilter p : Filter E)
          (𝓝 ⟪y,y⟫_ℂ) :=
        ((continuous_inner (𝕜 := ℂ)).comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hy
      have h₂ : Tendsto (fun e : E => ⟪T (ε e),y⟫_ℂ) (omegaEscapeFilter p : Filter E) (𝓝 0) := by
        refine ((omega_edge_basis_weakly_null (T.adjoint y)).mono_left
          (omega_escape_filter_cofinite p)).congr' (Eventually.of_forall (fun e => ?_))
        exact T.adjoint_inner_right (ε e) y
      exact tendsto_nhds_unique h₁ h₂
    exact hz ▸ hy

private def vectorRead (T : D) (e : E) : ℂ := ⟪ε e,T (ε e)⟫_ℂ

private theorem vector_read_bound (T : D) (e : E) : ‖vectorRead T e‖ ≤ ‖T‖ := by
    calc
      _ ≤ ‖ε e‖ * ‖T (ε e)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ε e‖ * (‖T‖ * ‖ε e‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = _ := by rw [omegaComplexEdgeBasis.orthonormal.norm_eq_one, one_mul, mul_one]

private theorem vector_read_limit (p : OmegaNode TreeN.zero) (T : D) :
    ∃ z, Tendsto (vectorRead T) (omegaEscapeFilter p : Filter E) (𝓝 z) := by
    obtain ⟨z,_,hz⟩ := ultrafilter_compact_limit (omegaEscapeFilter p) (vectorRead T)
      (isCompact_closedBall (0 : ℂ) ‖T‖) (Eventually.of_forall (fun e => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact vector_read_bound T e))
    exact ⟨z,hz⟩

private def escapeValue (p : OmegaNode TreeN.zero) (T : D) : ℂ :=
    Classical.choose (vector_read_limit p T)

private theorem escape_value_tendsto (p : OmegaNode TreeN.zero) (T : D) :
    Tendsto (vectorRead T) (omegaEscapeFilter p : Filter E) (𝓝 (escapeValue p T)) :=
    Classical.choose_spec (vector_read_limit p T)

def omegaSingularEscapeState (p : OmegaNode TreeN.zero) : D →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := escapeValue p
        map_add' := fun T U => by
          apply tendsto_nhds_unique (escape_value_tendsto p (T+U))
          refine ((escape_value_tendsto p T).add (escape_value_tendsto p U)).congr'
            (Eventually.of_forall (fun e => ?_))
          exact (inner_add_right (ε e) (T (ε e)) (U (ε e))).symm
        map_smul' := fun c T => by
          apply tendsto_nhds_unique (escape_value_tendsto p (c • T))
          refine ((escape_value_tendsto p T).const_smul c).congr'
            (Eventually.of_forall (fun e => ?_))
          exact (inner_smul_right (ε e) (T (ε e)) c).symm }
      1 (fun T => by
        rw [one_mul]
        apply (isClosed_le continuous_norm continuous_const).mem_of_tendsto (escape_value_tendsto p T)
        exact Eventually.of_forall (vector_read_bound T))

theorem omega_singular_escape_state_one (p : OmegaNode TreeN.zero) :
    omegaSingularEscapeState p 1 = 1 := by
    apply tendsto_nhds_unique (escape_value_tendsto p 1)
    refine tendsto_const_nhds.congr' (Eventually.of_forall (fun e => ?_))
    change 1 = ⟪ε e,ε e⟫_ℂ
    rw [inner_self_eq_norm_sq_to_K, omegaComplexEdgeBasis.orthonormal.norm_eq_one]
    norm_num

theorem omega_singular_escape_state_positive (p : OmegaNode TreeN.zero) (T : D) :
    0 ≤ (omegaSingularEscapeState p (star T * T)).re := by
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (escape_value_tendsto p (star T * T))
    apply (isClosed_le continuous_const continuous_id).mem_of_tendsto ht
    refine Eventually.of_forall (fun e => ?_)
    change 0 ≤ (⟪ε e, T.adjoint (T (ε e))⟫_ℂ).re
    rw [T.adjoint_inner_right]
    exact inner_self_nonneg (𝕜 := ℂ) (x := T (ε e))

theorem omega_singular_escape_state_square_imag_zero (p : OmegaNode TreeN.zero) (T : D) :
    (omegaSingularEscapeState p (star T * T)).im = 0 := by
    have ht := Complex.continuous_im.continuousAt.tendsto.comp (escape_value_tendsto p (star T * T))
    apply tendsto_nhds_unique ht
    refine tendsto_const_nhds.congr' (Eventually.of_forall (fun e => ?_))
    change 0 = (⟪ε e, T.adjoint (T (ε e))⟫_ℂ).im
    rw [T.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_num [pow_two, Complex.mul_im]

theorem omega_singular_escape_state_compact (p : OmegaNode TreeN.zero) (T : D)
    (hT : IsCompactOperator (T : W → W)) : omegaSingularEscapeState p T = 0 := by
    apply tendsto_nhds_unique (escape_value_tendsto p T)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (omega_compact_escape_strong_zero p T hT).norm
    rw [norm_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => norm_nonneg _)
      (fun e => ?_)
    have he := norm_inner_le_norm (𝕜 := ℂ) (ε e) (T (ε e))
    rw [omegaComplexEdgeBasis.orthonormal.norm_eq_one, one_mul] at he
    exact he

theorem omega_singular_escape_state_sector (p : OmegaNode TreeN.zero) (a : A) :
    omegaSingularEscapeState p (omegaComplexSector p a) = 0 := by
    apply tendsto_nhds_unique (escape_value_tendsto p (omegaComplexSector p a))
    refine tendsto_const_nhds.congr' ((omega_escape_filter_sector p a).mono (fun e he => ?_))
    change 0 = ⟪ε e,omegaComplexSector p a (ε e)⟫_ℂ
    rw [he, inner_zero_right]

theorem omega_singular_escape_state_invariant (p : OmegaNode TreeN.zero) (a : A) (T : D) :
    omegaSingularEscapeState p (omegaComplexReflection p a * T * omegaComplexReflection p a) =
      omegaSingularEscapeState p T := by
    let R := omegaComplexReflection p a
    apply tendsto_nhds_unique (escape_value_tendsto p (R*T*R))
    refine (escape_value_tendsto p T).congr' ((omega_escape_filter_sector p a).mono (fun e he => ?_))
    have hr : R (ε e) = -(ε e) := by
      change (2 : ℂ) • omegaComplexSector p a (ε e) - ε e = _
      rw [he,smul_zero,zero_sub]
    have hs : R.adjoint = R := omega_complex_reflection_star p a
    change ⟪ε e,T (ε e)⟫_ℂ = ⟪ε e,R (T (R (ε e)))⟫_ℂ
    rw [← hs, R.adjoint_inner_right, hs, hr, map_neg, inner_neg_left, inner_neg_right, neg_neg]

end
end CNNAComparison
