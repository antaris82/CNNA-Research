import Bridge.CompactIdeal.CompactTransport
import Bridge.EdgeCStar.OmegaEdgeCStarCore
-- CR-dot-ebd99617 (claim 6150ce7cb4b44cd2a71857a249a3f9e0): accepted candidate file candidates/CR-dot-ebd99617be38475ba8f87b028d75ccef/6150ce7cb4b44cd2a71857a249a3f9e0/OmegaCompactClosure.lean, body verbatim; integrated as comparison module Bridge.CompactIdeal.OmegaCompactClosure.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy
open InnerProductSpace
open scoped InnerProductSpace

namespace CNNAComparison
noncomputable section

variable (p : OmegaNode TreeN.zero)
local notation "W" => OmegaComplexHilbert
local notation "D" => W →L[ℂ] W
local notation "A" => Subalgebra.topologicalClosure (omegaComplexSectorAlgebra p)

theorem omega_rankOne_mem_normClosure (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b))
    (x y : W) : rankOne ℂ x y ∈ A := by
    let v := omegaComplexInclude (omegaRealEmbed p (p3cxEtaAt p a [c]))
    obtain ⟨hNorm, hSeed⟩ := omega_complex_seed_rankOne p a c
    have hNonzero : v ≠ 0 := by
        intro h
        change ⟪v,v⟫_ℂ = 1 at hNorm
        rw [h, inner_zero_left] at hNorm
        exact zero_ne_one hNorm
    exact rankOne_mem_closed_orbit_algebra _ (omega_complex_sectorAlgebra_star p) v hSeed
        (omega_complex_nonzero_cyclic p v hNonzero) x y

theorem omega_compact_mem_normClosure (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b))
    (T : D) (hT : IsCompactOperator (T : W → W)) : T ∈ A :=
    compact_in_closed_rankOne_algebra A isClosed_closure (omega_rankOne_mem_normClosure p a c) T hT

theorem omega_compactIdeal_image_eq (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) :
    Subtype.val '' (compactIdealIn A : Set A) = {T : D | IsCompactOperator (T : W → W)} := by
    ext T
    constructor
    · rintro ⟨V,hV,rfl⟩
      exact (mem_compactIdealIn_iff A V).mp hV
    · intro h
      refine ⟨⟨T,omega_compact_mem_normClosure p a c T h⟩, ?_, rfl⟩
      exact (mem_compactIdealIn_iff A _).mpr h

theorem omega_compactQuotient_mul_comm (x y : (compactIdealIn A).ringCon.Quotient) :
    x*y=y*x :=
    compactIdealIn_quotient_mul_comm A
        (fun X Y => omega_complex_normClosure_commutator_compact p _ _ X.property Y.property) x y

theorem omega_normClosure_representation_contains_compacts
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
    (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b))
    (f : A →ₐ[ℂ] (V →L[ℂ] V)) (hf : Continuous f)
    (hstar : ∀ X Y : A, (X : D).adjoint = (Y : D) → (f X).adjoint = f Y)
    (hSchur : ∀ T : V →L[ℂ] V, (∀ X : A, Commute T (f X)) → ∃ z : ℂ, T = z • 1)
    (T : V →L[ℂ] V) (hT : IsCompactOperator (T : V → V)) : T ∈ f.range := by
    have hSourceAdj (X : A) : star (X : D) ∈ A := by
        have hc : IsClosed (A : Set D) := isClosed_closure
        let ad : D ≃ₗᵢ⋆[ℂ] D := ContinuousLinearMap.adjoint
        have hpre := hc.preimage ad.continuous
        have hsub : (omegaComplexSectorAlgebra p : Set D) ⊆ ad ⁻¹' (A : Set D) := by
            intro T hT
            exact (omegaComplexSectorAlgebra p).le_topologicalClosure
                (omega_complex_sectorAlgebra_star p T hT)
        exact closure_minimal hsub hpre X.property
    have hAdj (T : V →L[ℂ] V) (hT : T ∈ f.range) : star T ∈ f.range := by
        obtain ⟨X,rfl⟩ := hT
        refine ⟨⟨star (X : D), hSourceAdj X⟩,?_⟩
        exact (hstar X _ rfl).symm
    have hSchur' (T : V →L[ℂ] V) (hT : ∀ U : f.range, Commute T (U : V →L[ℂ] V)) :
        ∃ z : ℂ, T = z • 1 := hSchur T (fun X => hT ⟨f X,⟨X,rfl⟩⟩)
    have hcyc (u : V) (hu : u ≠ 0) : DenseRange (fun T : A => f T u) := by
        intro x
        apply closure_mono _ (dense_orbit_of_scalar_commutant f.range hAdj hSchur' u hu x)
        rintro _ ⟨X,rfl⟩
        obtain ⟨Y,hY⟩ := X.property
        exact ⟨Y,congrArg (fun T : V →L[ℂ] V => T u) hY⟩
    let v := omegaComplexInclude (omegaRealEmbed p (p3cxEtaAt p a [c]))
    have hR := omega_rankOne_mem_normClosure p a c
    have hInner : ⟪v,v⟫_ℂ = 1 := (omega_complex_seed_rankOne p a c).1
    have hv : ‖v‖ = 1 := by
        have hsq : ‖v‖ ^ 2 = 1 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ),hInner,RCLike.one_re]
        nlinarith [norm_nonneg v]
    have hc (X Y : A) := omega_complex_normClosure_commutator_compact p _ _ X.property Y.property
    by_cases hz : f ⟨rankOne ℂ v v,hR v v⟩ = 0
    · exact representation_killing_seed_is_onto A isClosed_closure hR hc f hf v hv hz hSchur T
    · exact compact_image_of_surviving_seed A hR (omega_compact_mem_normClosure p a c) f hstar v hz hv hcyc T hT

end
end CNNAComparison
