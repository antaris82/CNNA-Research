import Bridge.StrongClosure.PrimitiveNativeComparison
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveOrbitDense.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveOrbitDense.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "e" => fun o => p3daBinaryMode o []

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {o : N} (ρ : CompatibleWords E o)

noncomputable def primitiveOrbit : Set E :=
    Set.range (fun w : List OmegaHaarAnchorIndex => ρ.wordEquiv w (ρ.embed (e o)))

noncomputable def primitiveClosedSpan : Submodule ℝ E :=
    (Submodule.span ℝ (primitiveOrbit ρ)).topologicalClosure

theorem primitiveOrbit_subset_closedSpan :
    primitiveOrbit ρ ⊆ primitiveClosedSpan ρ :=
    fun _ hx => (Submodule.span ℝ (primitiveOrbit ρ)).le_topologicalClosure
        (Submodule.subset_span hx)

theorem word_symm_is_word (hd : DenseRange ρ.embed) (w : List OmegaHaarAnchorIndex) :
    ∃ v, (ρ.wordEquiv v).toEquiv = (ρ.wordEquiv w).symm.toEquiv := by
    apply (ρ.primitivePerms_iff_finite_word hd _).mp
    exact ρ.primitivePerms.inv_mem (ρ.word_perm_mem w)

theorem embedded_primitive_orthogonal_zero (hd : DenseRange ρ.embed) (x : H o)
    (hx : ρ.embed x ∈ (primitiveClosedSpan ρ)ᗮ) : ρ.embed x = 0 := by
    have hz : x = omegaHaarCompletion_zero o := by
        apply ρ.native_tests_zero
        intro w
        obtain ⟨v, hv⟩ := word_symm_is_word ρ hd w
        have hh := (ρ.wordEquiv w).inner_map_map (ρ.embed x)
            ((ρ.wordEquiv w).symm (ρ.embed (e o)))
        rw [(ρ.wordEquiv w).apply_symm_apply] at hh
        have hv' : (ρ.wordEquiv v) (ρ.embed (e o)) =
            (ρ.wordEquiv w).symm (ρ.embed (e o)) :=
            congrArg (fun f : Equiv.Perm E => f (ρ.embed (e o))) hv
        rw [hh, ← hv', real_inner_comm (ρ.wordEquiv v (ρ.embed (e o))) (ρ.embed x)]
        exact hx _ (primitiveOrbit_subset_closedSpan ρ ⟨v, rfl⟩)
    rw [hz, ρ.embed_zero]

theorem primitive_orthogonal_eq_bot_of_lift (hd : DenseRange ρ.embed)
    (hlift : ∀ x ∈ (primitiveClosedSpan ρ)ᗮ, ∃ v, ρ.embed v = x) :
    (primitiveClosedSpan ρ)ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    obtain ⟨v, rfl⟩ := hlift x hx
    exact embedded_primitive_orthogonal_zero ρ hd v hx

theorem primitive_closedSpan_eq_top_of_lift (hd : DenseRange ρ.embed)
    [(primitiveClosedSpan ρ).HasOrthogonalProjection]
    (hlift : ∀ x ∈ (primitiveClosedSpan ρ)ᗮ, ∃ v, ρ.embed v = x) :
    primitiveClosedSpan ρ = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp (primitive_orthogonal_eq_bot_of_lift ρ hd hlift)

end CNNAComparison.PrimitiveClosure
