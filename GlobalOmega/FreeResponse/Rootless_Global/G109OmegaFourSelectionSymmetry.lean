import Rootless_Global.G106IndependentNestedResponse
import TreeFoundation.RayAutomorphism
import Rootless_Global.G0bEnergyDomain

open ListOps

namespace LocalStar
namespace Rootless

/-- A selection containing `a` and excluding `b` cannot be invariant under
    their explicitly constructed transposition.  This assumes precisely the
    indicated permutation invariance and nothing about a physical response. -/
theorem omegaChildSelection_not_swap_invariant
    (S : List TreeN) (a b : TreeN)
    (ha : InL a S) (hb : ¬ InL b S) :
    ¬ (∀ c : TreeN,
      InL c S ↔ InL (RayAutomorphism.swap a b c) S) := by
  intro h
  have hSel : InL (RayAutomorphism.swap a b a) S := (h a).mp ha
  rw [RayAutomorphism.swap_left] at hSel
  exact hb hSel

/-- A four-child local slice is not selected invariantly under all Ω-child
    label transpositions if one other child exists.  The distinctness
    hypothesis states that this is an actual four-label selection. -/
theorem omegaFourChildren_not_fully_swap_invariant
    (a b c d extra : TreeN)
    (_hfour : NodupL [a, b, c, d])
    (hout : ¬ InL extra [a, b, c, d]) :
    ¬ (∀ x : TreeN,
      InL x [a, b, c, d] ↔
        InL (RayAutomorphism.swap a extra x) [a, b, c, d]) := by
  exact omegaChildSelection_not_swap_invariant
    [a, b, c, d] a extra (Or.inl rfl) hout

/-- Exact-four active child labels are a response-dependent predicate.
    Neither its existence nor its cardinality follows from the primitive tree. -/
def OmegaFourActiveChildSupport (axis : TreeN)
    (U : OmegaNode axis → QStar) (v : OmegaNode axis)
    (a b c d : TreeN) : Prop :=
  NodupL [a, b, c, d] ∧
    ∀ e : TreeN,
      InL e [a, b, c, d] ↔ omegaEdgeDrop axis U (v, e) ≠ 𝟘

/-- If the response has exactly four active children, their *unlabelled set*
    is uniquely determined.  Their order remains noncanonical. -/
theorem omegaFourActiveChildSupport_unique_set
    (axis : TreeN) (U : OmegaNode axis → QStar) (v : OmegaNode axis)
    (a b c d a' b' c' d' : TreeN)
    (h : OmegaFourActiveChildSupport axis U v a b c d)
    (h' : OmegaFourActiveChildSupport axis U v a' b' c' d') :
    ∀ e : TreeN,
      InL e [a, b, c, d] ↔ InL e [a', b', c', d'] := by
  intro e
  exact (h.2 e).trans (h'.2 e).symm

/-- Constant potentials provide an explicit obstruction to a universal
    four-active-child rule.  This does not exclude nonconstant responses
    with exactly four active children. -/
theorem omegaConstant_not_fourActive
    (axis : TreeN) (v : OmegaNode axis) (q : QStar)
    (a b c d : TreeN) :
    ¬ OmegaFourActiveChildSupport axis (fun _ => q) v a b c d := by
  intro h
  have ha : InL a [a, b, c, d] := Or.inl rfl
  have hdrop : omegaEdgeDrop axis (fun _ => q) (v, a) ≠ 𝟘 :=
    (h.2 a).mp ha
  exact hdrop (omegaEdgeDrop_const axis q (v, a))

end Rootless
end LocalStar
