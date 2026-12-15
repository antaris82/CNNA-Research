import Bridge.StrongClosure.NativeStrongClosure
import Mathlib.Analysis.InnerProductSpace.Orthonormal
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate NativeHaarInfiniteCarrier.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.NativeHaarInfiniteCarrier.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {o : N} (ρ : CompatibleWords E o)

noncomputable def binaryDepthProbes (n : ℕ) : E :=
    ρ.embed (p3daBinaryMode o (List.replicate n p3daBinaryChild))

theorem binaryDepthProbes_orthonormal : Orthonormal ℝ (binaryDepthProbes ρ) := by
    refine orthonormal_iff_ite.mpr (fun n m => ?_)
    by_cases h : n = m
    · subst m
      rw [ite_eq_left rfl, binaryDepthProbes, ρ.embed_pair, p3da_binary_mode_unit,
          CNNAComparison.real_one]
    · have hwords : (List.replicate n p3daBinaryChild : R248Word TreeN.zero) ≠
          List.replicate m p3daBinaryChild := by
        intro he
        apply h
        simpa only [List.length_replicate] using congrArg List.length he
      rw [ite_eq_right h, binaryDepthProbes, binaryDepthProbes, ρ.embed_pair,
          p3da_binary_mode_orth _ _ _ hwords, CNNAComparison.real_zero]

include ρ in
theorem compatible_response_not_finiteDimensional : ¬FiniteDimensional ℝ E := by
    intro h
    let : FiniteDimensional ℝ E := h
    exact Module.Finite.not_linearIndependent_of_infinite (binaryDepthProbes ρ)
        (binaryDepthProbes_orthonormal ρ).linearIndependent

include ρ in
theorem compatible_response_nontrivial : Nontrivial E := by
    have hu := ρ.seed_unit
    have hn : ρ.embed (p3daBinaryMode o []) ≠ 0 := by
        intro h
        rw [h, inner_zero_right] at hu
        exact zero_ne_one hu
    exact nontrivial_of_ne _ _ hn

variable [CompleteSpace E]

theorem native_primitive_closures_of_compatible_totality (hd : DenseRange ρ.embed)
    (hlift : ∀ x ∈ (primitiveClosedSpan ρ)ᗮ, ∃ v : H o, ρ.embed v = x) :
    (closure (Set.range (fun w : List OmegaHaarAnchorIndex => (ρ.wordEquiv w : E → E))) =
        Set.range (fun T : E →ₗᵢ[ℝ] E => (T : E → E))) ∧
    (closure (Set.range (fun w : List OmegaHaarAnchorIndex => strongStarAction (ρ.wordEquiv w))) =
        Set.range (fun T : E ≃ₗᵢ[ℝ] E => strongStarAction T)) := by
    have : Nontrivial E := compatible_response_nontrivial ρ
    exact native_primitive_closures_of_annihilator_lift ρ hd hlift
        (compatible_response_not_finiteDimensional ρ)

end CNNAComparison.PrimitiveClosure
