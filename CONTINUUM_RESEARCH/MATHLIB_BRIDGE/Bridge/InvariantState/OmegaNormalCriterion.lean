import Bridge.InvariantState.OmegaNormalObstruction
-- CL-23a (claim 542fa4c4a887453db87989c524e01e7b): accepted candidate file candidates/CL-23a/542fa4c4a887453db87989c524e01e7b/OmegaNormalCriterion.lean, body verbatim; integrated as comparison module Bridge.InvariantState.OmegaNormalCriterion.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open Filter LocalStar LocalStar.Rootless Energy
open scoped Topology InnerProductSpace BigOperators

namespace CNNAComparison
noncomputable section

local notation "W" => OmegaComplexHilbert
local notation "D" => W →L[ℂ] W
local notation "A" => OmegaHaarAnchorIndex
local notation "E" => OmegaRealEdge
local notation "ε" => omegaComplexEdgeBasis
local notation "r" => InnerProductSpace.rankOne ℂ

private def omegaRankForm (F : D →L[ℂ] ℂ) : W →L⋆[ℂ] W →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ W D ℂ F).comp ((InnerProductSpace.rankOne ℂ : W →L[ℂ] W →L⋆[ℂ] D).flip)

def omegaRankMatrix (F : D →L[ℂ] ℂ) : D :=
    (InnerProductSpace.continuousLinearMapOfBilin (omegaRankForm F)).adjoint

theorem omega_rank_matrix_apply (F : D →L[ℂ] ℂ) (x y : W) :
    F (r x y) = ⟪y,omegaRankMatrix F x⟫_ℂ := by
    rw [omegaRankMatrix, ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
    rfl

def omegaFiniteEdgeProjection (s : Finset E) : D :=
    ∑ e ∈ s, r (ε e) (ε e)

set_option maxHeartbeats 1000000 in
theorem omega_finite_edge_projections_strongly_exhaust (x : W) :
    Tendsto (fun s : Finset E => omegaFiniteEdgeProjection s x) atTop (𝓝 x) := by
    have h := omegaComplexEdgeBasis.hasSum_repr x
    have he (s : Finset E) :
        omegaFiniteEdgeProjection s x = ∑ e ∈ s, (omegaComplexEdgeBasis.repr x) e • ε e := by
      unfold omegaFiniteEdgeProjection
      rw [sum_apply]
      apply Finset.sum_congr rfl
      intro e _
      exact congrArg (fun c : ℂ => c • ε e) (omegaComplexEdgeBasis.repr_apply_apply x e).symm
    refine Tendsto.congr' (Eventually.of_forall (fun s => (he s).symm)) ?_
    exact h

private theorem rankOne_basis_quadratic_nonneg (e : E) (x : W) :
    0 ≤ (⟪x,r (ε e) (ε e) x⟫_ℂ).re := by
    let P := r (ε e) (ε e)
    have hP : P * P = P := InnerProductSpace.isIdempotentElem_rankOne_self
      (omegaComplexEdgeBasis.orthonormal.norm_eq_one e)
    have hs : P.adjoint = P := InnerProductSpace.adjoint_rankOne _ _
    change 0 ≤ (⟪x,P x⟫_ℂ).re
    have h := P.adjoint_inner_right x (P x)
    rw [hs] at h
    change ⟪x,(P*P) x⟫_ℂ = ⟪P x,P x⟫_ℂ at h
    rw [hP] at h
    rw [h]
    exact inner_self_nonneg (𝕜 := ℂ) (x := P x)

private theorem omega_finite_edge_projection_quadratic_sum (s : Finset E) (x : W) :
    (⟪x,omegaFiniteEdgeProjection s x⟫_ℂ).re = ∑ e ∈ s, (⟪x,r (ε e) (ε e) x⟫_ℂ).re := by
    unfold omegaFiniteEdgeProjection
    rw [sum_apply, inner_sum]
    exact map_sum Complex.reCLM _ _

theorem omega_finite_edge_projection_increasing (s t : Finset E) (h : s ⊆ t) (x : W) :
    (⟪x,omegaFiniteEdgeProjection s x⟫_ℂ).re ≤ (⟪x,omegaFiniteEdgeProjection t x⟫_ℂ).re := by
    rw [omega_finite_edge_projection_quadratic_sum, omega_finite_edge_projection_quadratic_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg h (fun e _ _ => rankOne_basis_quadratic_nonneg e x)

private theorem omega_edge_projection_quadratic_limit (x : W) :
    Tendsto (fun s : Finset E => (⟪x,omegaFiniteEdgeProjection s x⟫_ℂ).re)
      atTop (𝓝 (⟪x,x⟫_ℂ).re) :=
    (Complex.continuous_re.comp ((continuous_inner (𝕜 := ℂ)).comp
      (continuous_const.prodMk continuous_id))).continuousAt.tendsto.comp
      (omega_finite_edge_projections_strongly_exhaust x)

theorem omega_finite_edge_projection_le_one (s : Finset E) (x : W) :
    (⟪x,omegaFiniteEdgeProjection s x⟫_ℂ).re ≤ (⟪x,x⟫_ℂ).re := by
    apply ge_of_tendsto (omega_edge_projection_quadratic_limit x)
    exact (eventually_ge_atTop s).mono (fun t ht => omega_finite_edge_projection_increasing s t ht x)

theorem omega_finite_edge_projection_least_upper (T : D)
    (hT : ∀ s : Finset E, ∀ x : W, (⟪x,omegaFiniteEdgeProjection s x⟫_ℂ).re ≤ (⟪x,T x⟫_ℂ).re)
    (x : W) : (⟪x,x⟫_ℂ).re ≤ (⟪x,T x⟫_ℂ).re :=
    le_of_tendsto (omega_edge_projection_quadratic_limit x) (Eventually.of_forall (fun s => hT s x))

theorem omega_no_invariant_normal_basis_net (p : OmegaNode TreeN.zero) (F : D →L[ℂ] ℂ)
    (hOne : F 1 = 1)
    (hInv : ∀ a X, F (omegaComplexReflection p a * X * omegaComplexReflection p a) = F X) :
    ¬ Tendsto (fun s : Finset E => F (omegaFiniteEdgeProjection s)) atTop (𝓝 (F 1)) := by
    intro hlim
    have hdiag : HasSum (fun e : E => ⟪ε e,omegaRankMatrix F (ε e)⟫_ℂ) 1 := by
      change Tendsto (fun s : Finset E => ∑ e ∈ s, ⟪ε e,omegaRankMatrix F (ε e)⟫_ℂ) atTop (𝓝 1)
      rw [hOne] at hlim
      refine hlim.congr' (Eventually.of_forall (fun s => ?_))
      unfold omegaFiniteEdgeProjection
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e _
      exact omega_rank_matrix_apply F (ε e) (ε e)
    exact omega_no_invariant_normal_density p F hInv
      ⟨omegaRankMatrix F,omega_rank_matrix_apply F,hdiag⟩

end
end CNNAComparison
