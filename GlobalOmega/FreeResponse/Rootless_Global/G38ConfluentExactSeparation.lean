import Rootless_Global.G37ConfluentSeparation

open ListOps

namespace LocalStar
namespace Rootless

/-- A primitive cut cannot change membership in its forward cone when one
    moves along a *different* parent edge. This is the local reason why
    all terminal-separating edges lie on the confluent path. -/
theorem omegaCone_parent_iff_away_from_edge
    (e : OmegaOrientedEdge TreeN.zero) (w : OmegaNode TreeN.zero)
    (h : (omegaParent TreeN.zero w, omegaIncoming TreeN.zero w) ≠ e) :
    OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) w ↔
      OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2)
        (omegaParent TreeN.zero w) := by
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  have hdiff : omegaParent TreeN.zero w ≠ e.1 ∨
      omegaIncoming TreeN.zero w ≠ e.2 := by
    by_cases hp : omegaParent TreeN.zero w = e.1
    · right
      intro hd
      apply h
      exact Prod.ext hp hd
    · exact Or.inl hp
  have hw := omega_inCone_avoid_iff TreeN.zero e.1 e.2
    (OmegaAvoidReach.forward (omegaParent TreeN.zero w)
      (omegaIncoming TreeN.zero w) hdiff)
  rw [omegaStep_parent] at hw
  exact hw.symm

/-- If an upward parent segment does not traverse a cut, its endpoints
    have the same membership in that cut's descendant component. -/
theorem omegaUpEdges_cone_iff_avoiding
    (w : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    ∀ n : TreeN, ¬ InL e (omegaUpEdges w n) →
      (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) w ↔
        OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2)
          (omegaParentIter TreeN.zero w n)) := by
  intro n
  induction n generalizing w with
  | nil =>
      intro _
      exact Iff.rfl
  | cons c n ih =>
      cases c
      intro hnot
      have hhead : (omegaParent TreeN.zero w, omegaIncoming TreeN.zero w) ≠ e := by
        intro he
        apply hnot
        change InL e ((omegaParent TreeN.zero w, omegaIncoming TreeN.zero w) ::
          omegaUpEdges (omegaParent TreeN.zero w) n)
        exact Or.inl he.symm
      have htail : ¬ InL e (omegaUpEdges (omegaParent TreeN.zero w) n) := by
        intro he
        apply hnot
        change InL e ((omegaParent TreeN.zero w, omegaIncoming TreeN.zero w) ::
          omegaUpEdges (omegaParent TreeN.zero w) n)
        exact Or.inr he
      have hstep := omegaCone_parent_iff_away_from_edge e w hhead
      have hrest := ih (omegaParent TreeN.zero w) htail
      have hresult := hstep.trans hrest
      change OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) w ↔
        OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2)
          (omegaParentIter TreeN.zero w (TreeN.succ n))
      rw [← omegaParentIter_start_parent]
      exact hresult

/-- The missing reverse direction of R38: every primitive edge that
    separates the terminals must occur on the constructed simple path. -/
theorem omegaConfluentPath_separating_edge_on_path
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (e : OmegaOrientedEdge TreeN.zero)
    (hsep : omegaEdgeSeparatesTerminals e.1 e.2 u v) :
    InL e (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength)) := by
  cases hb : memB e (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength)) with
  | true =>
      exact (memB_iff e _).mp hb
  | false =>
      have hnot : ¬ InL e (appL (omegaUpEdges u p.leftLength)
          (omegaUpEdges v p.rightLength)) := by
        intro he
        have ht := (memB_iff e _).mpr he
        rw [hb] at ht
        cases ht
      have hleft : ¬ InL e (omegaUpEdges u p.leftLength) := by
        intro he
        exact hnot (inL_appL_left (omegaUpEdges v p.rightLength) he)
      have hright : ¬ InL e (omegaUpEdges v p.rightLength) := by
        intro he
        exact hnot (inL_appL_right (omegaUpEdges u p.leftLength) he)
      have hl := omegaUpEdges_cone_iff_avoiding u e p.leftLength hleft
      have hr := omegaUpEdges_cone_iff_avoiding v e p.rightLength hright
      rw [p.leftAt] at hl
      rw [p.rightAt] at hr
      cases hsep with
      | inl h =>
          have hcu := hl.mpr (hr.mp h.2)
          exact (h.1 hcu).elim
      | inr h =>
          have hcv := hr.mpr (hl.mp h.1)
          exact (h.2 hcv).elim

/-- Exact equality, rather than merely containment, of the certified
    confluent-path edges and the primitive pair-separation predicate. -/
theorem omegaConfluentPath_edge_iff_separating
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (e : OmegaOrientedEdge TreeN.zero) :
    InL e (appL (omegaUpEdges u p.leftLength)
      (omegaUpEdges v p.rightLength)) ↔
      omegaEdgeSeparatesTerminals e.1 e.2 u v := by
  constructor
  · exact omegaConfluentPath_edges_separate u v p e
  · exact omegaConfluentPath_separating_edge_on_path u v p e

/-- The older exact finite-separation set from G13 and the new simple
    confluent path identify the very same primitive edges. -/
theorem omegaConfluentPath_eq_any_exact_separating_set
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ e : OmegaOrientedEdge TreeN.zero,
      InL e F ↔ omegaEdgeSeparatesTerminals e.1 e.2 u v) :
    ∀ e : OmegaOrientedEdge TreeN.zero,
      InL e F ↔ InL e (appL (omegaUpEdges u p.leftLength)
        (omegaUpEdges v p.rightLength)) := by
  intro e
  exact (hF e).trans (omegaConfluentPath_edge_iff_separating u v p e).symm

end Rootless
end LocalStar
