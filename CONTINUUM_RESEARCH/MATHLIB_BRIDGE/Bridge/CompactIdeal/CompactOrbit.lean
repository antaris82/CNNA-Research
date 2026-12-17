import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
-- CR-dot-ebd99617 (claim 6150ce7cb4b44cd2a71857a249a3f9e0): accepted candidate file candidates/CR-dot-ebd99617be38475ba8f87b028d75ccef/6150ce7cb4b44cd2a71857a249a3f9e0/CompactOrbit.lean, body verbatim; integrated as comparison module Bridge.CompactIdeal.CompactOrbit.
-- No import line was renamed; all other lines are unchanged.

open scoped InnerProductSpace
open InnerProductSpace ContinuousLinearMap

namespace CNNAComparison
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
local notation "D" => W →L[ℂ] W

theorem rankOne_mem_closed_orbit_algebra (L : Subalgebra ℂ D)
    (hstar : ∀ T ∈ L, star T ∈ L) (v : W) (hv : rankOne ℂ v v ∈ L)
    (hd : DenseRange (fun T : L => (T : D) v)) (x y : W) :
    rankOne ℂ x y ∈ L.topologicalClosure := by
    have hc : IsClosed (L.topologicalClosure : Set D) := isClosed_closure
    have hh (S T : L) : rankOne ℂ ((S : D) v) ((T : D) v) ∈ L := by
        have h := mul_mem (mul_mem S.property hv) (hstar (T : D) T.property)
        change ((S : D) ∘L rankOne ℂ v v) ∘L (T : D).adjoint ∈ L at h
        rw [comp_rankOne, rankOne_comp, adjoint_adjoint] at h
        exact h
    have h₁ (z : W) (T : L) : rankOne ℂ z ((T : D) v) ∈ L.topologicalClosure := by
        let F : W →L[ℂ] D := (rankOne ℂ).flip ((T : D) v)
        have hpre := hc.preimage F.continuous
        have hsub : Set.range (fun S : L => (S : D) v) ⊆ F ⁻¹' (L.topologicalClosure : Set D) := by
            rintro _ ⟨S, rfl⟩
            exact L.le_topologicalClosure (hh S T)
        exact closure_minimal hsub hpre (hd z)
    let G : W →L⋆[ℂ] D := rankOne ℂ x
    have hpre := hc.preimage G.continuous
    have hsub : Set.range (fun T : L => (T : D) v) ⊆ G ⁻¹' (L.topologicalClosure : Set D) := by
        rintro _ ⟨T, rfl⟩
        exact h₁ x T
    exact closure_minimal hsub hpre (hd y)

theorem compact_in_closed_rankOne_submodule (A : Submodule ℂ D)
    (hA : IsClosed (A : Set D)) (hRank : ∀ x y : W, rankOne ℂ x y ∈ A)
    (T : D) (hT : IsCompactOperator (T : W → W)) : T ∈ A := by
    classical
    change T ∈ (A : Set D)
    rw [← hA.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let B := T '' Metric.closedBall (0 : W) 1
    have hB : IsCompact (closure B) := (show IsCompactOperator T.toLinearMap from hT).isCompact_closure_image_closedBall 1
    obtain ⟨s, _, hs, hcov⟩ := hB.finite_cover_balls (half_pos hε)
    let U : Submodule ℂ W := Submodule.span ℂ s
    let : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ hs
    let b := stdOrthonormalBasis ℂ U
    let F : D := U.starProjection ∘L T
    have hF : F ∈ A := by
        have he : F = ∑ i, rankOne ℂ (b i : W) (T.adjoint (b i : W)) := by
            ext x
            rw [sum_apply]
            change U.starProjection (T x) = _
            rw [show U.starProjection (T x) = (U.orthogonalProjectionOnto (T x) : W) from rfl,
                b.orthogonalProjectionOnto_apply_eq_sum]
            push_cast
            apply Finset.sum_congr rfl
            intro i _
            rw [rankOne_apply, adjoint_inner_left]
        rw [he]
        exact sum_mem fun i _ => hRank _ _
    have hbnd : ‖T - F‖ ≤ ε/2 := by
        apply opNorm_le_of_unit_norm (half_pos hε).le
        intro x hx
        have hTx : T x ∈ closure B := subset_closure ⟨x, by
            rw [Metric.mem_closedBall, dist_zero_right, hx], rfl⟩
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hTx)
        have hdist : ‖T x - y‖ < ε/2 := by
            simpa only [dist_eq_norm] using Metric.mem_ball.mp hxy
        change ‖T x - U.starProjection (T x)‖ ≤ ε/2
        rw [← dist_eq_norm, U.dist_starProjection_eq_infDist]
        exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hy)).trans
            (by simpa only [dist_eq_norm] using hdist.le)
    refine ⟨F, hF, ?_⟩
    rw [dist_eq_norm]
    exact hbnd.trans_lt (half_lt_self hε)

theorem compact_in_closed_rankOne_algebra (A : Subalgebra ℂ D)
    (hA : IsClosed (A : Set D)) (hRank : ∀ x y : W, rankOne ℂ x y ∈ A)
    (T : D) (hT : IsCompactOperator (T : W → W)) : T ∈ A :=
    compact_in_closed_rankOne_submodule A.toSubmodule hA hRank T hT

end
end CNNAComparison
