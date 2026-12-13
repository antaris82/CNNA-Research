import Rootless_Global.G30ConfluentSearch
import Rootless_Ends.H1e5aBackwardRaySimple
import Foundation.ListSums

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Primitive edges met when moving from `v` backwards exactly `n` steps.
    Each edge is stored in its canonical parent-to-child orientation. -/
def omegaUpEdges (v : OmegaNode TreeN.zero) :
    TreeN → List (OmegaOrientedEdge TreeN.zero)
  | [] => []
  | _ :: n =>
      (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
        omegaUpEdges (omegaParent TreeN.zero v) n

theorem omegaUpEdges_count (v : OmegaNode TreeN.zero) :
    ∀ n : TreeN, countL (omegaUpEdges v n) = n := by
  intro n
  induction n generalizing v with
  | nil => rfl
  | cons c n ih =>
      cases c
      change TreeN.succ (countL (omegaUpEdges (omegaParent TreeN.zero v) n)) =
        TreeN.succ n
      rw [ih]

/-- The incoming primitive edge of `v` has terminal vertex exactly `v`. -/
theorem omegaUpEdge_child (v : OmegaNode TreeN.zero) :
    omegaStep TreeN.zero (omegaParent TreeN.zero v)
      (omegaIncoming TreeN.zero v) = v :=
  omegaStep_parent TreeN.zero v

/-- Exact telescoping of oriented primitive voltage drops on an upward
    segment.  This uses no energy minimization, effective weights or charts. -/
theorem omegaUpEdges_telescoping
    (U : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero) :
    ∀ n : TreeN,
      sumL (omegaUpEdges v n) (omegaEdgeDrop TreeN.zero U) =
        U (omegaParentIter TreeN.zero v n) + -U v := by
  intro n
  induction n generalizing v with
  | nil =>
      change 𝟘 = U v + -U v
      exact (add_neg_cancel (U v)).symm
  | cons c n ih =>
      cases c
      change omegaEdgeDrop TreeN.zero U
          (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) +
          sumL (omegaUpEdges (omegaParent TreeN.zero v) n)
            (omegaEdgeDrop TreeN.zero U) =
        U (omegaParentIter TreeN.zero v (TreeN.succ n)) + -U v
      rw [ih (omegaParent TreeN.zero v)]
      change (U (omegaParent TreeN.zero v) +
          -U (omegaStep TreeN.zero (omegaParent TreeN.zero v)
            (omegaIncoming TreeN.zero v))) +
          (U (omegaParentIter TreeN.zero (omegaParent TreeN.zero v) n) +
            -U (omegaParent TreeN.zero v)) = _
      rw [omegaStep_parent, omegaParentIter_start_parent]
      rw [add_comm (U (omegaParent TreeN.zero v) + -U v)
        (U (omegaParentIter TreeN.zero v (TreeN.succ n)) +
          -U (omegaParent TreeN.zero v))]
      exact CRing.sub_add_sub
        (U (omegaParentIter TreeN.zero v (TreeN.succ n)))
        (U (omegaParent TreeN.zero v)) (U v)

/-- A finite certificate for the confluent of two arbitrary Ω vertices.
    The indices are actual primitive parent steps; minimality prohibits
    visiting a common tail twice. -/
structure OmegaConfluentPath (u v : OmegaNode TreeN.zero) where
  meet : OmegaNode TreeN.zero
  leftLength : TreeN
  rightLength : TreeN
  leftAt : omegaParentIter TreeN.zero u leftLength = meet
  rightAt : omegaParentIter TreeN.zero v rightLength = meet
  minimal : ∀ root : OmegaNode TreeN.zero,
    OmegaInCone TreeN.zero root u → OmegaInCone TreeN.zero root v →
      OmegaInCone TreeN.zero root meet

/-- Existence of a path certificate is proved from the primitive meeting
    theorem and the bounded algorithm; no indefinite choice is used. -/
theorem omegaConfluentPath_exists (u v : OmegaNode TreeN.zero) :
    ∃ _p : OmegaConfluentPath u v, True := by
  obtain ⟨meet, hl, hr, hmin⟩ := omega_confluent_exists u v
  obtain ⟨m, hm⟩ := omegaParentIter_from_cone TreeN.zero meet u hl
  obtain ⟨n, hn⟩ := omegaParentIter_from_cone TreeN.zero meet v hr
  exact ⟨⟨meet, m, n, hm, hn, hmin⟩, trivial⟩

/-- The ordered primitive edge walk: first upward from `u`, then downward
    from the confluent to `v`.  Edge pairs always retain the original
    parent-to-child orientation.  The split index is `leftLength`. -/
def omegaOrderedPathEdges {u v : OmegaNode TreeN.zero}
    (p : OmegaConfluentPath u v) :
    List (OmegaOrientedEdge TreeN.zero) :=
  appL (omegaUpEdges u p.leftLength)
    (List.reverse (omegaUpEdges v p.rightLength))

def omegaConfluentDistance {u v : OmegaNode TreeN.zero}
    (p : OmegaConfluentPath u v) : TreeN :=
  p.leftLength + p.rightLength

/-- The exact endpoint-potential identity associated with an arbitrary
    certified primitive path.  No geodesic energy formula is assumed. -/
theorem omegaConfluentPath_drop_identity
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (U : OmegaNode TreeN.zero → QStar) :
    sumL (omegaUpEdges v p.rightLength) (omegaEdgeDrop TreeN.zero U) +
      -sumL (omegaUpEdges u p.leftLength) (omegaEdgeDrop TreeN.zero U) =
        U u + -U v := by
  rw [omegaUpEdges_telescoping U v p.rightLength,
    omegaUpEdges_telescoping U u p.leftLength, p.leftAt, p.rightAt]
  calc
    (U p.meet + -U v) + -(U p.meet + -U u) =
        (U p.meet + -U v) + (U u + -U p.meet) := by
      rw [LocalStar.neg_sub_eq]
    _ = (U u + -U p.meet) + (U p.meet + -U v) := add_comm _ _
    _ = U u + -U v := CRing.sub_add_sub _ _ _

/-- The confluent vertex is independent of a certificate's search depth. -/
theorem omegaConfluentPath_meet_unique
    (u v : OmegaNode TreeN.zero)
    (p q : OmegaConfluentPath u v) : p.meet = q.meet := by
  have hpu : OmegaInCone TreeN.zero p.meet u := by
    rw [← p.leftAt]
    exact omegaParentIter_inCone u p.leftLength
  have hpv : OmegaInCone TreeN.zero p.meet v := by
    rw [← p.rightAt]
    exact omegaParentIter_inCone v p.rightLength
  have hqu : OmegaInCone TreeN.zero q.meet u := by
    rw [← q.leftAt]
    exact omegaParentIter_inCone u q.leftLength
  have hqv : OmegaInCone TreeN.zero q.meet v := by
    rw [← q.rightAt]
    exact omegaParentIter_inCone v q.rightLength
  exact omegaInCone_antisymm p.meet q.meet
    (q.minimal p.meet hpu hpv) (p.minimal q.meet hqu hqv)

/-- A genuine least-common-ancestor path has uniquely determined numbers
    of primitive parent steps in each arm. -/
theorem omegaConfluentPath_lengths_unique
    (u v : OmegaNode TreeN.zero)
    (p q : OmegaConfluentPath u v) :
    p.leftLength = q.leftLength ∧ p.rightLength = q.rightLength := by
  have hc := omegaConfluentPath_meet_unique u v p q
  constructor
  · apply omegaParentIter_injective TreeN.zero u
    exact p.leftAt.trans (hc.trans q.leftAt.symm)
  · apply omegaParentIter_injective TreeN.zero v
    exact p.rightAt.trans (hc.trans q.rightAt.symm)

/-- Even though the path may be supplied by different finite meeting
    certificates, its graph distance is independent of those certificates. -/
theorem omegaConfluentDistance_unique
    (u v : OmegaNode TreeN.zero)
    (p q : OmegaConfluentPath u v) :
    omegaConfluentDistance p = omegaConfluentDistance q := by
  obtain ⟨hl, hr⟩ := omegaConfluentPath_lengths_unique u v p q
  unfold omegaConfluentDistance
  rw [hl, hr]

end Rootless
end LocalStar
