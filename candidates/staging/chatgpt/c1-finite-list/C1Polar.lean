import C1RealModulus
import Mathlib.Analysis.Normed.Operator.Extend

namespace CNNAComparison.RealModulus

noncomputable section

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

local notation "A" => V →L[ℝ] V

private theorem dense_selfAdjoint {H : A} (hs : star H = H) (hi : Function.Injective H) :
    DenseRange H := by
    have hc := H.orthogonal_ker
    have hi' : H.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
    rw [← ContinuousLinearMap.star_eq_adjoint, hs, hi', Submodule.bot_orthogonal_eq_top] at hc
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hc.symm

omit [CompleteSpace V] in
private theorem equal_on_range {H : A} (hd : DenseRange H) (S T : A)
    (h : ∀ x, S (H x) = T (H x)) : ∀ x, S x = T x :=
    congrFun (hd.equalizer S.continuous T.continuous (funext h))

theorem polar (K : A) (hk : star K = -K) (hb : ‖K‖ ≤ 2) (hi : Function.Injective K) :
    ∃ H J : A, star H = H ∧ (∀ x, 0 ≤ ⟪x, H x⟫_ℝ) ∧ H * H = star K * K ∧
        DenseRange H ∧ K = J * H ∧ Commute H J ∧
        (∀ x, ‖J x‖ = ‖x‖) ∧ (∀ x, J (J x) = -x) := by
    obtain ⟨H, hs, hp, hc, hh⟩ := modulus K hk hb
    have hsq : H * H = star K * K := by rw [hk, neg_mul, hh]
    have hn (x : V) : ‖K x‖ = ‖H x‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            ← K.adjoint_inner_right, ← H.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, hs]
        exact congrArg (fun S : A => ⟪x, S x⟫_ℝ) hsq.symm
    have hhj : Function.Injective H := by
        intro x y he
        apply hi
        apply sub_eq_zero.mp
        rw [← map_sub, ← norm_eq_zero, hn, map_sub, he, sub_self, norm_zero]
    have hd := dense_selfAdjoint hs hhj
    let j := K.toLinearMap.extendOfIsometry (e := H.toLinearMap) hd hn
    let J := j.toContinuousLinearMap
    have hj (x : V) : J (H x) = K x :=
        K.toLinearMap.extendOfIsometry_eq (e := H.toLinearMap) hd hn x
    have hcomm : ∀ x, H (J x) = J (H x) := by
        apply equal_on_range hd (H * J) (J * H)
        intro x
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hj, hj]
        exact congrArg (fun T : A => T x) hc.eq
    refine ⟨H, J, hs, hp, hsq, hd, ContinuousLinearMap.ext (fun x => (hj x).symm),
        ContinuousLinearMap.ext hcomm, j.norm_map, ?_⟩
    apply equal_on_range hd (J * J) (-(1 : A))
    intro x
    apply hhj
    change H (J (J (H x))) = H (-(H x))
    rw [hj, hcomm, hj, map_neg]
    have he : H (H x) = -K (K x) := congrArg (fun T : A => T x) hh
    rw [he, neg_neg]

end

end CNNAComparison.RealModulus
