import Bridge.WordApproximation.ActualCoreComplete
import Bridge.StrongClosure.NativeStrongClosureLower
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.Ring
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/19284977f6fd498fa0103264a2d2f65a/ActualPrimitiveWords.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.ActualPrimitiveWords.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.CL72Density

open OmegaPair PrimitiveClosure

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "V" => RealCore
local notation "R" => omegaHaarCompletion_reflection

def linearIsometryOfInner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
        (f : X → X) (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ x y) : X →ₗᵢ[ℝ] X where
    toFun := f
    map_add' x y := by
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, h]
        ring
    map_smul' t x := by
        apply sub_eq_zero.mp
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, RingHom.id_apply, h]
        ring
    norm_map' x := by
        change ‖f x‖ = ‖x‖
        have hsq := h x x
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
        nlinarith [norm_nonneg (f x), norm_nonneg x]

def actualGenerator (p : N) (a : OmegaHaarAnchorIndex) : V p ≃ₗᵢ[ℝ] V p := by
    let T := linearIsometryOfInner (fun x : V p => R p a x) (fun x y =>
        congrArg realValue (omegaHaarCompletion_reflection_pair p a x y))
    refine LinearIsometryEquiv.ofSurjective T (fun x => ⟨R p a x,?_⟩)
    exact omegaHaarCompletion_reflection_involution p a x

theorem actual_generator_apply (p : N) (a : OmegaHaarAnchorIndex) (x : V p) :
        actualGenerator p a x = R p a x := rfl

def actualWords (p : N) : CompatibleWords (V p) p where
    embed := id
    embed_pair _ _ := rfl
    generator := actualGenerator p
    embed_generator := actual_generator_apply p

theorem actual_word_apply (p : N) (w : List OmegaHaarAnchorIndex) (x : V p) :
        (actualWords p).wordEquiv w x = p3psWord p w x :=
    (actualWords p).word_apply_native w x

theorem actual_words_closed_span_top (p : N) : primitiveClosedSpan (actualWords p) = ⊤ := by
    let : CompleteSpace (V p) := actual_real_core_complete p
    let : CompleteSpace (primitiveClosedSpan (actualWords p)) :=
        completeSpace_coe_iff_isComplete.mpr
            ((Submodule.span ℝ (primitiveOrbit (actualWords p))).isClosed_topologicalClosure.isComplete)
    exact primitive_closedSpan_eq_top_of_lift (actualWords p) denseRange_id (fun x _ => ⟨x,rfl⟩)

def actualBinaryProbes (p : N) (n : ℕ) : V p :=
    p3daBinaryMode p (List.replicate n p3daBinaryChild)

theorem actual_binary_probes_orthonormal (p : N) : Orthonormal ℝ (actualBinaryProbes p) := by
    refine orthonormal_iff_ite.mpr (fun n m => ?_)
    by_cases h : n = m
    · subst m
      rw [ite_eq_left rfl]
      change realValue (omegaHaarCompletion_pair p
         (p3daBinaryMode p (List.replicate n p3daBinaryChild))
         (p3daBinaryMode p (List.replicate n p3daBinaryChild))) = 1
      rw [p3da_binary_mode_unit, real_one]
    · have hwords : (List.replicate n p3daBinaryChild : R248Word TreeN.zero) ≠
            List.replicate m p3daBinaryChild := by
          intro he
          apply h
          simpa only [List.length_replicate] using congrArg List.length he
      rw [ite_eq_right h]
      change realValue (omegaHaarCompletion_pair p
         (p3daBinaryMode p (List.replicate n p3daBinaryChild))
         (p3daBinaryMode p (List.replicate m p3daBinaryChild))) = 0
      rw [p3da_binary_mode_orth _ _ _ hwords,real_zero]

private theorem actual_core_infiniteDimensional (p : N) : ¬FiniteDimensional ℝ (V p) := by
    intro h
    let : FiniteDimensional ℝ (V p) := h
    exact Module.Finite.not_linearIndependent_of_infinite (actualBinaryProbes p)
        (actual_binary_probes_orthonormal p).linearIndependent

private theorem actual_core_nontrivial (p : N) : Nontrivial (V p) :=
    nontrivial_of_ne _ _ ((actual_binary_probes_orthonormal p).ne_zero 0)

theorem actual_words_approximate_on_finset (p : N) (T : V p →ₗᵢ[ℝ] V p)
        (s : Finset (V p)) (ε : ℝ) (hε : 0 < ε) :
        ∃ w : List OmegaHaarAnchorIndex, ∀ x ∈ s, dist (p3psWord p w x : V p) (T x) < ε := by
    let : CompleteSpace (V p) := actual_real_core_complete p
    let : Nontrivial (V p) := actual_core_nontrivial p
    obtain ⟨w,hw⟩ := primitive_strong_lower_of_total (actualWords p) denseRange_id
        (actual_words_closed_span_top p) (actual_core_infiniteDimensional p)
        T s ε hε
    exact ⟨w,fun x hx => (actual_word_apply p w x) ▸ hw x hx⟩

end

end CNNAComparison.CL72Density

#print axioms CNNAComparison.CL72Density.actual_generator_apply
#print axioms CNNAComparison.CL72Density.actual_words_closed_span_top
#print axioms CNNAComparison.CL72Density.actual_words_approximate_on_finset
