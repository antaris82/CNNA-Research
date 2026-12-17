import Bridge.InvariantState.OmegaInvariantState
-- CL-23a (claim 542fa4c4a887453db87989c524e01e7b): accepted candidate file candidates/CL-23a/542fa4c4a887453db87989c524e01e7b/OmegaNormalObstruction.lean, body verbatim; integrated as comparison module Bridge.InvariantState.OmegaNormalObstruction.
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
local notation "r" => InnerProductSpace.rankOne ℂ

theorem omega_compact_scalar_zero (p : OmegaNode TreeN.zero) (c : ℂ)
    (hc : IsCompactOperator ((c • (1 : D)) : W → W)) : c = 0 := by
    have hn := (omega_compact_escape_strong_zero p (c • (1 : D)) hc).norm
    rw [norm_zero] at hn
    have ht : Tendsto (fun _ : E => ‖c‖) (omegaEscapeFilter p : Filter E) (𝓝 0) := by
      refine hn.congr' (Eventually.of_forall (fun e => ?_))
      change ‖c • ε e‖ = ‖c‖
      rw [norm_smul, omegaComplexEdgeBasis.orthonormal.norm_eq_one, mul_one]
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

private theorem inner_ext_right (x y : W) (h : ∀ z : W, ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ) : x = y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_right, h (x-y), sub_self]

theorem omega_reflection_conjugates_rankOne (p : OmegaNode TreeN.zero) (a : A) (x y : W) :
    omegaComplexReflection p a * r x y * omegaComplexReflection p a =
      r (omegaComplexReflection p a x) (omegaComplexReflection p a y) := by
    let R := omegaComplexReflection p a
    have hs : R.adjoint = R := omega_complex_reflection_star p a
    apply ContinuousLinearMap.ext
    intro z
    change R (r x y (R z)) = r (R x) (R y) z
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul]
    have h := R.adjoint_inner_right y z
    rw [hs] at h
    rw [h]

theorem omega_invariant_matrix_witness_scalar (p : OmegaNode TreeN.zero) (F : D → ℂ) (T : D)
    (hmat : ∀ x y, F (r x y) = ⟪y,T x⟫_ℂ)
    (hInv : ∀ a X, F (omegaComplexReflection p a * X * omegaComplexReflection p a) = F X) :
    ∃ c : ℂ, T = c • (1 : D) := by
    have hsec (a : A) : Commute T (omegaComplexSector p a) := by
      let R := omegaComplexReflection p a
      let P := omegaComplexSector p a
      have hs : R.adjoint = R := omega_complex_reflection_star p a
      have hr : R * R = 1 := omega_complex_reflection_involutive p a
      have hin : R*T*R = T := by
        apply ContinuousLinearMap.ext
        intro x
        apply inner_ext_right
        intro y
        have h := hInv a (r x y)
        rw [omega_reflection_conjugates_rankOne, hmat, hmat] at h
        change ⟪y,R (T (R x))⟫_ℂ = ⟪y,T x⟫_ℂ
        rw [← hs, R.adjoint_inner_right, hs]
        exact h
      have hcomm : T*R = R*T := by
        calc
          _ = (R*T*R)*R := congrArg (fun S : D => S*R) hin.symm
          _ = _ := by rw [mul_assoc (R*T) R R, hr, mul_one]
      change T * ((2 : ℂ) • P - 1) = ((2 : ℂ) • P - 1) * T at hcomm
      rw [mul_sub, sub_mul, mul_one, one_mul, Algebra.mul_smul_comm (2 : ℂ) T P,
        Algebra.smul_mul_assoc (2 : ℂ) P T] at hcomm
      change T*P = P*T
      apply (smul_right_injective (M := D) (by norm_num : (2 : ℂ) ≠ 0))
      exact sub_left_inj.mp hcomm
    exact omega_complex_commutant_scalar p T hsec

theorem omega_invariant_compact_matrix_witness_zero (p : OmegaNode TreeN.zero) (F : D → ℂ) (T : D)
    (hT : IsCompactOperator (T : W → W))
    (hmat : ∀ x y, F (r x y) = ⟪y,T x⟫_ℂ)
    (hInv : ∀ a X, F (omegaComplexReflection p a * X * omegaComplexReflection p a) = F X) :
    T = 0 := by
    obtain ⟨c,rfl⟩ := omega_invariant_matrix_witness_scalar p F T hmat hInv
    rw [omega_compact_scalar_zero p c hT, zero_smul ℂ (1 : D)]

theorem omega_no_invariant_normal_density (p : OmegaNode TreeN.zero) (F : D → ℂ)
    (hInv : ∀ a X, F (omegaComplexReflection p a * X * omegaComplexReflection p a) = F X) :
    ¬ ∃ T : D, (∀ x y, F (r x y) = ⟪y,T x⟫_ℂ) ∧
      HasSum (fun e : E => ⟪ε e,T (ε e)⟫_ℂ) 1 := by
    rintro ⟨T,hmat,htrace⟩
    obtain ⟨c,rfl⟩ := omega_invariant_matrix_witness_scalar p F T hmat hInv
    have hc : (fun e : E => ⟪ε e,(c • (1 : D)) (ε e)⟫_ℂ) = fun _ => c := by
      funext e
      change ⟪ε e,c • ε e⟫_ℂ = c
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
        omegaComplexEdgeBasis.orthonormal.norm_eq_one]
      norm_num
    rw [hc] at htrace
    have ht := htrace.summable.tendsto_cofinite_zero.mono_left (omega_escape_filter_cofinite p)
    have hz : c = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    subst c
    exact one_ne_zero (htrace.unique hasSum_zero)

end
end CNNAComparison
