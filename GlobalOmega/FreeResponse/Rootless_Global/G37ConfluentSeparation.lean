import Rootless_Global.G35ConfluentPathNoRepeat
import Rootless_Global.G13PrimitivePath

open ListOps

namespace LocalStar
namespace Rootless

/-- Each edge on the two-arm confluent path separates its two terminal
    vertices. The strict-below-confluent fact, not a local chart, excludes
    the opposite terminal from the edge's forward cone. -/
theorem omegaConfluentPath_edges_separate
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength))) :
    omegaEdgeSeparatesTerminals e.1 e.2 u v := by
  cases inL_appL_cases (omegaUpEdges u p.leftLength)
    (omegaUpEdges v p.rightLength) he with
  | inl hu =>
      have hcu := omegaUpEdges_child_inCone u p.leftLength e hu
      have hnot : ¬ OmegaInCone TreeN.zero
          (omegaStep TreeN.zero e.1 e.2) v := by
        intro hcv
        have hminimal := p.minimal (omegaStep TreeN.zero e.1 e.2) hcu hcv
        have hbelow := omegaUpEdges_child_not_above_end u p.leftLength e hu
        rw [p.leftAt] at hbelow
        exact hbelow hminimal
      exact Or.inr ⟨hcu, hnot⟩
  | inr hv =>
      have hcv := omegaUpEdges_child_inCone v p.rightLength e hv
      have hnot : ¬ OmegaInCone TreeN.zero
          (omegaStep TreeN.zero e.1 e.2) u := by
        intro hcu
        have hminimal := p.minimal (omegaStep TreeN.zero e.1 e.2) hcu hcv
        have hbelow := omegaUpEdges_child_not_above_end v p.rightLength e hv
        rw [p.rightAt] at hbelow
        exact hbelow hminimal
      exact Or.inl ⟨hnot, hcv⟩

/-- The ordered confluent path is contained in any exact finite terminal
    separation set supplied by the already existing primitive G13 theorem.
    The reverse inclusion is a separate still-open set-identification lemma. -/
theorem omegaConfluentPath_subset_exact_separating_edges
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero),
      NodupL F ∧
      (∀ e : OmegaOrientedEdge TreeN.zero,
        InL e F ↔ omegaEdgeSeparatesTerminals e.1 e.2 u v) ∧
      (∀ e : OmegaOrientedEdge TreeN.zero,
        InL e (appL (omegaUpEdges u p.leftLength)
          (omegaUpEdges v p.rightLength)) → InL e F) := by
  obtain ⟨F, hF, hEq⟩ := omega_exact_finite_pair_separating_edges u v
  refine ⟨F, hF, hEq, ?_⟩
  intro e he
  exact (hEq e).mpr (omegaConfluentPath_edges_separate u v p e he)

end Rootless
end LocalStar
