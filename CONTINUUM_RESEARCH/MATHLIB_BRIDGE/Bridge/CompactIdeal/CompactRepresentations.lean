import Bridge.CompactIdeal.CompactQuotient
-- CR-dot-ebd99617 (claim 6150ce7cb4b44cd2a71857a249a3f9e0): accepted candidate file candidates/CR-dot-ebd99617be38475ba8f87b028d75ccef/6150ce7cb4b44cd2a71857a249a3f9e0/CompactRepresentations.lean, body verbatim; integrated as comparison module Bridge.CompactIdeal.CompactRepresentations.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open scoped InnerProductSpace
open InnerProductSpace ContinuousLinearMap

namespace CNNAComparison
noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (A : Subalgebra ℂ (W →L[ℂ] W))

omit [CompleteSpace V] in
theorem representation_kills_compacts_of_kills_unit_seed
    (hA : IsClosed (A : Set (W →L[ℂ] W)))
    (hRank : ∀ x y : W, rankOne ℂ x y ∈ A)
    (f : A →ₐ[ℂ] (V →L[ℂ] V)) (hf : Continuous f)
    (v : W) (hv : ⟪v,v⟫_ℂ = 1) (hz : f ⟨rankOne ℂ v v,hRank v v⟩ = 0)
    (T : A) (hT : IsCompactOperator ((T : W →L[ℂ] W) : W → W)) : f T = 0 := by
    let J : Submodule ℂ (W →L[ℂ] W) :=
        Submodule.map A.toSubmodule.subtype (LinearMap.ker f.toLinearMap)
    have hJ : IsClosed (J : Set (W →L[ℂ] W)) :=
        hA.isClosedMap_subtype_val _ (isClosed_singleton.preimage hf)
    have hR (x y : W) : rankOne ℂ x y ∈ J := by
        let X : A := ⟨rankOne ℂ x v,hRank x v⟩
        let Y : A := ⟨rankOne ℂ v y,hRank v y⟩
        let E : A := ⟨rankOne ℂ v v,hRank v v⟩
        refine ⟨X*E*Y, ?_, ?_⟩
        · change f (X*E*Y) = 0
          rw [map_mul,map_mul,hz,mul_zero,zero_mul]
        · change (rankOne ℂ x v ∘L rankOne ℂ v v) ∘L rankOne ℂ v y = rankOne ℂ x y
          rw [rankOne_comp_rankOne,hv,one_smul,rankOne_comp_rankOne,hv,one_smul]
    obtain ⟨S,hS,hEq⟩ := compact_in_closed_rankOne_submodule J hJ hR _ hT
    have hEq' : S = T := Subtype.ext hEq
    exact hEq' ▸ hS

omit [CompleteSpace V] in
theorem representation_killing_seed_is_onto
    [Nontrivial V] (hA : IsClosed (A : Set (W →L[ℂ] W)))
    (hRank : ∀ x y : W, rankOne ℂ x y ∈ A)
    (hComm : ∀ X Y : A, IsCompactOperator
        (((X : W →L[ℂ] W)*(Y : W →L[ℂ] W)-(Y : W →L[ℂ] W)*(X : W →L[ℂ] W)) : W → W))
    (f : A →ₐ[ℂ] (V →L[ℂ] V)) (hf : Continuous f)
    (v : W) (hv : ‖v‖ = 1) (hz : f ⟨rankOne ℂ v v,hRank v v⟩ = 0)
    (hSchur : ∀ T : V →L[ℂ] V, (∀ a : A, Commute T (f a)) → ∃ c : ℂ, T = c • 1) :
    Function.Surjective f := by
    have hInner : ⟪v,v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hv,RCLike.ofReal_one,one_pow]
    have hCom (T U : A) : Commute (f T) (f U) := by
        apply sub_eq_zero.mp
        rw [← map_mul,← map_mul,← map_sub]
        exact representation_kills_compacts_of_kills_unit_seed A hA hRank f hf v hInner hz _ (hComm T U)
    intro T
    have hForall (U : A) : ∃ c : ℂ, f U = c • 1 := hSchur (f U) (hCom U)
    have hT : ∀ U : A, Commute T (f U) := by
        intro U
        obtain ⟨c,hc⟩ := hForall U
        rw [hc]
        exact (Commute.one_right T).smul_right c
    obtain ⟨c,hc⟩ := hSchur T hT
    exact ⟨c • 1, (map_smul f c (1 : A)).trans (by rw [map_one,← hc])⟩

theorem dense_orbit_of_scalar_commutant
    (B : Subalgebra ℂ (V →L[ℂ] V))
    (hAdj : ∀ T ∈ B, star T ∈ B)
    (hSchur : ∀ T : V →L[ℂ] V, (∀ a : B, Commute T (a : V →L[ℂ] V)) → ∃ z : ℂ, T = z • 1)
    (u : V) (hu : u ≠ 0) : DenseRange (fun T : B => (T : V →L[ℂ] V) u) := by
    let orbit : Submodule ℂ V :=
        { carrier := Set.range (fun T : B => (T : V →L[ℂ] V) u)
          zero_mem' := ⟨0,rfl⟩
          add_mem' := by rintro _ _ ⟨S,rfl⟩ ⟨T,rfl⟩; exact ⟨S+T,rfl⟩
          smul_mem' := by rintro r _ ⟨T,rfl⟩; exact ⟨r • T,rfl⟩ }
    let U := orbit.topologicalClosure
    have hc : IsClosed (U : Set V) := isClosed_closure
    have hInv (T : B) (x : V) (hx : x ∈ U) : (T : V →L[ℂ] V) x ∈ U := by
        have hpre := hc.preimage (T : V →L[ℂ] V).continuous
        have hsub : (orbit : Set V) ⊆ (T : V →L[ℂ] V) ⁻¹' (U : Set V) := by
            rintro _ ⟨S,rfl⟩
            apply Submodule.le_topologicalClosure
            exact ⟨T*S,rfl⟩
        exact closure_minimal hsub hpre hx
    have hPerp (T : B) (x : V) (hx : x ∈ Uᗮ) : (T : V →L[ℂ] V) x ∈ Uᗮ := by
        apply (Submodule.mem_orthogonal U _).mpr
        intro y hy
        rw [← adjoint_inner_left]
        exact (Submodule.mem_orthogonal U x).mp hx _ (hInv ⟨star (T : V →L[ℂ] V),hAdj _ T.property⟩ y hy)
    let : CompleteSpace U := hc.completeSpace_coe
    have hCom (T : B) : Commute U.starProjection (T : V →L[ℂ] V) := by
        apply ContinuousLinearMap.ext
        intro x
        change U.starProjection ((T : V →L[ℂ] V) x) = (T : V →L[ℂ] V) (U.starProjection x)
        apply Submodule.eq_starProjection_of_mem_orthogonal
        · exact hInv T _ (U.starProjection_apply_mem _)
        · rw [← map_sub]
          exact hPerp T _ (U.sub_starProjection_mem_orthogonal x)
    obtain ⟨r, hr⟩ := hSchur U.starProjection hCom
    have huU : u ∈ U := Submodule.le_topologicalClosure orbit ⟨1,rfl⟩
    have hru : r • u = (1:ℂ) • u := by
        have h := U.starProjection_eq_self_iff.mpr huU
        rw [hr] at h
        change r • u = u at h
        rw [h,one_smul]
    have hr1 := smul_left_injective ℂ hu hru
    have hAll : U = ⊤ := by
        apply top_unique
        intro y _
        apply U.starProjection_eq_self_iff.mp
        rw [hr,hr1,one_smul]
        rfl
    apply dense_iff_closure_eq.mpr
    change (U : Set V) = Set.univ
    rw [hAll]
    rfl

end
end CNNAComparison
