import Rootless_Global.G31ConfluentOrderedPath
import Foundation.ListSums

open ListOps

namespace LocalStar
namespace Rootless

/-- Transitivity of the primitive descendant-cone order, derived from
    concatenation of primitive words. -/
theorem omegaConfluentCone_trans
    (a b c : OmegaNode TreeN.zero)
    (hab : OmegaInCone TreeN.zero a b)
    (hbc : OmegaInCone TreeN.zero b c) :
    OmegaInCone TreeN.zero a c := by
  obtain ⟨w, hw⟩ := hab
  obtain ⟨t, ht⟩ := hbc
  refine ⟨t ++ w, ?_⟩
  rw [← omega_descend_comp TreeN.zero a w t, hw, ht]

/-- Every upward edge is still on the ancestor chain of its starting vertex.
    This is a statement about actual primitive edge endpoints. -/
theorem omegaUpEdges_child_inCone
    (v : OmegaNode TreeN.zero) :
    ∀ n : TreeN, ∀ e : OmegaOrientedEdge TreeN.zero,
      InL e (omegaUpEdges v n) →
        OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) v := by
  intro n
  induction n generalizing v with
  | nil =>
      intro e he
      exact he.elim
  | cons c n ih =>
      cases c
      intro e he
      change InL e ((omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
        omegaUpEdges (omegaParent TreeN.zero v) n) at he
      cases he with
      | inl h =>
          rw [h]
          rw [omegaStep_parent]
          exact ⟨[], rfl⟩
      | inr h =>
          exact omegaInCone_parent_extend
            (omegaStep TreeN.zero e.1 e.2) v
            (ih (omegaParent TreeN.zero v) e h)

/-- The last endpoint of an upward segment lies strictly *above* the child
    of each traversed edge. This rules out meeting the parent tail twice. -/
theorem omegaUpEdges_child_not_above_end
    (v : OmegaNode TreeN.zero) :
    ∀ n : TreeN, ∀ e : OmegaOrientedEdge TreeN.zero,
      InL e (omegaUpEdges v n) →
        ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2)
          (omegaParentIter TreeN.zero v n) := by
  intro n
  induction n generalizing v with
  | nil =>
      intro e he
      exact he.elim
  | cons c n ih =>
      cases c
      intro e he
      change InL e ((omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
        omegaUpEdges (omegaParent TreeN.zero v) n) at he
      cases he with
      | inl h =>
          intro hcone
          rw [h, omegaStep_parent] at hcone
          rw [show omegaParentIter TreeN.zero v (UnitChild.only :: n) =
              omegaParentIter TreeN.zero (omegaParent TreeN.zero v) n from
            (omegaParentIter_start_parent v n).symm] at hcone
          have htail := omegaParentIter_inCone (omegaParent TreeN.zero v) n
          have hback : OmegaInCone TreeN.zero v (omegaParent TreeN.zero v) :=
            omegaConfluentCone_trans v
              (omegaParentIter TreeN.zero (omegaParent TreeN.zero v) n)
              (omegaParent TreeN.zero v) hcone htail
          have hnot := omega_not_inCone_child_parent TreeN.zero
            (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v)
          apply hnot
          rw [omegaStep_parent]
          exact hback
      | inr h =>
          intro hcone
          rw [show omegaParentIter TreeN.zero v (UnitChild.only :: n) =
              omegaParentIter TreeN.zero (omegaParent TreeN.zero v) n from
            (omegaParentIter_start_parent v n).symm] at hcone
          exact (ih (omegaParent TreeN.zero v) e h) hcone

/-- No upward parent segment traverses any primitive edge twice. -/
theorem omegaUpEdges_nodup (v : OmegaNode TreeN.zero) :
    ∀ n : TreeN, NodupL (omegaUpEdges v n) := by
  intro n
  induction n generalizing v with
  | nil => exact trivial
  | cons c n ih =>
      cases c
      change NodupL ((omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
        omegaUpEdges (omegaParent TreeN.zero v) n)
      refine ⟨?_, ih (omegaParent TreeN.zero v)⟩
      intro he
      have hcone := omegaUpEdges_child_inCone
        (omegaParent TreeN.zero v) n
        (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) he
      change OmegaInCone TreeN.zero
        (omegaStep TreeN.zero (omegaParent TreeN.zero v)
          (omegaIncoming TreeN.zero v)) (omegaParent TreeN.zero v) at hcone
      exact (omega_not_inCone_child_parent TreeN.zero
        (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v)) hcone

/-- If an edge occurred on both arms, its child would be a common ancestor
    strictly below the least common ancestor. This cannot happen. -/
theorem omegaConfluentPath_arms_disjoint
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v) :
    ∀ e : OmegaOrientedEdge TreeN.zero,
      InL e (omegaUpEdges u p.leftLength) →
      InL e (omegaUpEdges v p.rightLength) → False := by
  intro e hu hv
  have hcu := omegaUpEdges_child_inCone u p.leftLength e hu
  have hcv := omegaUpEdges_child_inCone v p.rightLength e hv
  have hcommon := p.minimal (omegaStep TreeN.zero e.1 e.2) hcu hcv
  have hbelow := omegaUpEdges_child_not_above_end u p.leftLength e hu
  rw [p.leftAt] at hbelow
  exact hbelow hcommon

/-- A certified two-arm confluent path is a simple primitive edge path;
    no `NodupL` hypothesis needs to be supplied by the caller. -/
theorem omegaConfluentPath_edges_nodup
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v) :
    NodupL (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength)) := by
  exact nodup_appL_of_disj
    (omegaUpEdges u p.leftLength)
    (omegaUpEdges v p.rightLength)
    (omegaUpEdges_nodup u p.leftLength)
    (omegaUpEdges_nodup v p.rightLength)
    (omegaConfluentPath_arms_disjoint u v p)

end Rootless
end LocalStar
