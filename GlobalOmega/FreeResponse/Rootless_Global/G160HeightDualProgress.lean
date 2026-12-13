import Rootless_F0_A0.PrimitiveOmegaCore

open CSR CRing

namespace LocalStar
namespace Rootless

def omegaHeightOppositionMatch (axis : TreeN) (v w : OmegaNode axis) : Prop :=
  omegaHeight axis v + -(omegaHeight axis w) = TreeZ.zeroZ

theorem omegaSiblingSameHeight (axis : TreeN) (v : OmegaNode axis)
    (c d : TreeN) :
    omegaHeight axis (omegaStep axis v c) =
      omegaHeight axis (omegaStep axis v d) := by
  rw [omegaHeight_step, omegaHeight_step]

theorem omegaSiblingDistinctOfLabel (axis : TreeN) (v : OmegaNode axis)
    (c d : TreeN) (hcd : c ≠ d) :
    omegaStep axis v c ≠ omegaStep axis v d := by
  intro h
  exact hcd (omega_child_edge_unique axis h).2

theorem omegaHeightOpposition_has_two_matches (axis : TreeN)
    (v : OmegaNode axis) (c d : TreeN) (hcd : c ≠ d) :
    omegaHeightOppositionMatch axis (omegaStep axis v c) (omegaStep axis v c) ∧
    omegaHeightOppositionMatch axis (omegaStep axis v c) (omegaStep axis v d) ∧
    omegaStep axis v c ≠ omegaStep axis v d := by
  constructor
  · unfold omegaHeightOppositionMatch
    exact add_neg_cancel _
  · constructor
    · unfold omegaHeightOppositionMatch
      rw [← omegaSiblingSameHeight axis v c d]
      exact add_neg_cancel _
    · exact omegaSiblingDistinctOfLabel axis v c d hcd

end Rootless
end LocalStar
