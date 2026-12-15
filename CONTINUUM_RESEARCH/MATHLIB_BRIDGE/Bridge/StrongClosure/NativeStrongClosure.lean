import Bridge.StrongClosure.NativeStrongClosureLower
import Bridge.StrongClosure.ResponseProbeTopology
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate NativeStrongClosure.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.NativeStrongClosure.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
variable {o : N} (ρ : CompatibleWords E o)

theorem native_primitive_strong_closure (hd : DenseRange ρ.embed)
    (ht : primitiveClosedSpan ρ = ⊤) (hinf : ¬FiniteDimensional ℝ E) :
    closure (Set.range (fun w : List OmegaHaarAnchorIndex => (ρ.wordEquiv w : E → E))) =
        Set.range (fun T : E →ₗᵢ[ℝ] E => (T : E → E)) := by
    apply Set.Subset.antisymm
    · exact fun _ hx => strong_closure_range_upper ρ.wordEquiv hx
    · rintro x ⟨T,rfl⟩
      exact mem_closure_of_finite_probes _ _ (primitive_strong_lower_of_total ρ hd ht hinf T)

theorem native_primitive_strongStar_closure (hd : DenseRange ρ.embed)
    (ht : primitiveClosedSpan ρ = ⊤) (hinf : ¬FiniteDimensional ℝ E) :
    closure (Set.range (fun w : List OmegaHaarAnchorIndex => strongStarAction (ρ.wordEquiv w))) =
        Set.range (fun T : E ≃ₗᵢ[ℝ] E => strongStarAction T) := by
    apply Set.Subset.antisymm
    · exact fun _ hx => strongStar_closure_range_upper ρ.wordEquiv hx
    · rintro f ⟨T,rfl⟩
      apply mem_closure_of_finite_probes
      intro S ε hε
      classical
      let L : E ⊕ E → E := Sum.elim id (fun _ => 0)
      let R : E ⊕ E → E := Sum.elim (fun _ => 0) id
      obtain ⟨w, hwL, hwR⟩ := primitive_strongStar_lower_of_total ρ hd ht hinf T
          (S.image L) (S.image R) ε hε
      refine ⟨w,fun i hi => ?_⟩
      cases i with
      | inl x => exact hwL x (Finset.mem_image_of_mem L hi)
      | inr x => exact hwR x (Finset.mem_image_of_mem R hi)

theorem native_primitive_closures_of_annihilator_lift (hd : DenseRange ρ.embed)
    (hlift : ∀ x ∈ (primitiveClosedSpan ρ)ᗮ, ∃ v : H o, ρ.embed v = x)
    (hinf : ¬FiniteDimensional ℝ E) :
    (closure (Set.range (fun w : List OmegaHaarAnchorIndex => (ρ.wordEquiv w : E → E))) =
        Set.range (fun T : E →ₗᵢ[ℝ] E => (T : E → E))) ∧
    (closure (Set.range (fun w : List OmegaHaarAnchorIndex => strongStarAction (ρ.wordEquiv w))) =
        Set.range (fun T : E ≃ₗᵢ[ℝ] E => strongStarAction T)) := by
    let : CompleteSpace (primitiveClosedSpan ρ) :=
        completeSpace_coe_iff_isComplete.mpr
            ((Submodule.span ℝ (primitiveOrbit ρ)).isClosed_topologicalClosure.isComplete)
    have ht := primitive_closedSpan_eq_top_of_lift ρ hd hlift
    exact ⟨native_primitive_strong_closure ρ hd ht hinf,
        native_primitive_strongStar_closure ρ hd ht hinf⟩

theorem native_primitive_closures_of_surjective_carrier (h : Function.Surjective ρ.embed)
    (hinf : ¬FiniteDimensional ℝ E) :
    (closure (Set.range (fun w : List OmegaHaarAnchorIndex => (ρ.wordEquiv w : E → E))) =
        Set.range (fun T : E →ₗᵢ[ℝ] E => (T : E → E))) ∧
    (closure (Set.range (fun w : List OmegaHaarAnchorIndex => strongStarAction (ρ.wordEquiv w))) =
        Set.range (fun T : E ≃ₗᵢ[ℝ] E => strongStarAction T)) :=
    native_primitive_closures_of_annihilator_lift ρ h.denseRange (fun x _ => h x) hinf

end CNNAComparison.PrimitiveClosure
