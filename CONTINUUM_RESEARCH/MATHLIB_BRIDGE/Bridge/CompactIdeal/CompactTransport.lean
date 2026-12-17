import Bridge.CompactIdeal.CompactRepresentations
import Mathlib.Analysis.Normed.Module.Normalize
-- CR-dot-ebd99617 (claim 6150ce7cb4b44cd2a71857a249a3f9e0): accepted candidate file candidates/CR-dot-ebd99617be38475ba8f87b028d75ccef/6150ce7cb4b44cd2a71857a249a3f9e0/CompactTransport.lean, body verbatim; integrated as comparison module Bridge.CompactIdeal.CompactTransport.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open scoped InnerProductSpace
open InnerProductSpace ContinuousLinearMap

namespace CNNAComparison
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

set_option maxHeartbeats 1500000 in
theorem compact_image_of_surviving_seed
    (A : Subalgebra ℂ (W →L[ℂ] W))
    (hRank : ∀ x y : W, rankOne ℂ x y ∈ A)
    (hK : ∀ T : W →L[ℂ] W, IsCompactOperator (T : W → W) → T ∈ A)
    (f : A →ₐ[ℂ] (V →L[ℂ] V))
    (hstar : ∀ X Y : A, (X : W →L[ℂ] W).adjoint = (Y : W →L[ℂ] W) →
        (f X).adjoint = f Y)
    (v : W) (hne : f ⟨rankOne ℂ v v,hRank v v⟩ ≠ 0)
    (hv : ‖v‖ = 1)
    (hcyc : ∀ u : V, u ≠ 0 → DenseRange (fun T : A => f T u))
    (T : V →L[ℂ] V) (hT : IsCompactOperator (T : V → V)) : T ∈ f.range := by
    let E : A := ⟨rankOne ℂ v v,hRank v v⟩
    have hId : f E * f E = f E := by
        rw [← map_mul]
        exact congrArg f (Subtype.ext (isIdempotentElem_rankOne_self hv))
    have hex : ∃ x : V, f E x ≠ 0 := by
        by_contra! h
        exact hne (ContinuousLinearMap.ext h)
    obtain ⟨x,hx⟩ := hex
    let k : ℂ := (‖f E x‖ : ℂ)⁻¹
    let u : V := k • f E x
    have hu : ‖u‖ = 1 := by
        change ‖k • f E x‖ = 1
        rw [norm_smul,show ‖k‖ = ‖f E x‖⁻¹ by
            unfold k
            rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)],
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    have hEu : f E u = u := by
        change f E (k • f E x) = k • f E x
        rw [map_smul]
        exact congrArg (fun y : V => k • y) (DFunLike.congr_fun hId x)
    let R (z : W) : A := ⟨rankOne ℂ z v,hRank z v⟩
    let RO : W →L[ℂ] W →L⋆[ℂ] (W →L[ℂ] W) := rankOne ℂ
    have hRa (z w : W) : R (z+w) = R z + R w := by
        apply Subtype.ext
        change RO (z+w) v = RO z v + RO w v
        rw [map_add,add_apply]
    have hRs (c : ℂ) (z : W) : R (c • z) = c • R z := by
        apply Subtype.ext
        change RO (c • z) v = c • RO z v
        rw [map_smul,smul_apply]
    let J : W →ₗ[ℂ] V :=
        { toFun := fun z => f (R z) u
          map_add' := by intro z w; rw [hRa,map_add,add_apply]
          map_smul' := by intro c z; rw [hRs,map_smul f,smul_apply]; rfl }
    have hJ (z : W) : J z = f (R z) u := rfl
    have hInner (z w : W) : ⟪J z,J w⟫_ℂ = ⟪z,w⟫_ℂ := by
        let R' : A := ⟨rankOne ℂ v z,hRank v z⟩
        have hprod : R'*R w = ⟪z,w⟫_ℂ • E :=
            Subtype.ext (rankOne_comp_rankOne v z w v)
        have hAdj : (f (R z)).adjoint = f R' := hstar _ _ (adjoint_rankOne z v)
        have hu' : ⟪u,u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hu,RCLike.ofReal_one,one_pow]
        rw [hJ,hJ,← adjoint_inner_right,hAdj,← mul_apply_eq_comp,← map_mul,
            hprod,map_smul f,smul_apply,hEu,inner_smul_right,hu',mul_one]
    let U : W →ₗᵢ[ℂ] V := ⟨J,fun z => by
        have hn : ‖J z‖ ^ 2 = ‖z‖ ^ 2 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ),
            norm_sq_eq_re_inner (𝕜 := ℂ),hInner]
        nlinarith [norm_nonneg (J z),norm_nonneg z]⟩
    have hInter (S : A) (z : W) : U ((S : W →L[ℂ] W) z) = f S (U z) := by
        change J ((S : W →L[ℂ] W) z) = f S (J z)
        rw [hJ,hJ,← mul_apply_eq_comp,← map_mul]
        apply congrArg (fun g : A => f g u)
        exact Subtype.ext (comp_rankOne z v (S : W →L[ℂ] W)).symm
    have hSu : U v = u := hEu
    have hSurj : Function.Surjective U := by
        have hClosed : IsClosed (Set.range U) := U.isometry.isClosedEmbedding.isClosed_range
        have hSub : Set.range (fun S : A => f S u) ⊆ Set.range U := by
            rintro _ ⟨S,rfl⟩
            exact ⟨(S : W →L[ℂ] W) v, (hInter S v).trans (congrArg (f S) hSu)⟩
        have hUn : u ≠ 0 := fun h => by rw [h,norm_zero] at hu; exact zero_ne_one hu
        intro z
        exact closure_minimal hSub hClosed (hcyc u hUn z)
    let Q := LinearIsometryEquiv.ofSurjective U hSurj
    let S : W →L[ℂ] W := Q.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (T ∘L Q.toContinuousLinearEquiv.toContinuousLinearMap)
    have hS : IsCompactOperator (S : W → W) :=
        (hT.comp_clm Q.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
            Q.symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨⟨S,hK S hS⟩,?_⟩
    change f ⟨S,hK S hS⟩ = T
    ext z
    obtain ⟨w,rfl⟩ := hSurj z
    rw [← hInter]
    change Q (Q.symm (T (Q w))) = T (Q w)
    exact Q.apply_symm_apply _

end
end CNNAComparison
