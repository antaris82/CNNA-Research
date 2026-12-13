import Rootless_Ends.H1bBackwardEnd
import Rootless_Global.G0tPrimitiveEdgeCut

open ListOps

namespace LocalStar
namespace Rootless

/-- Every iterated primitive parent is an ancestor.  This proof only uses
    the primitive parent/child inverse and finite word concatenation. -/
theorem omegaParentIter_inCone (v : OmegaNode TreeN.zero) :
    ∀ n : TreeN, OmegaInCone TreeN.zero
      (omegaParentIter TreeN.zero v n) v := by
  intro n
  induction n with
  | nil => exact ⟨[], rfl⟩
  | cons c n ih =>
      cases c
      obtain ⟨w, hw⟩ := ih
      refine ⟨w ++ [omegaIncoming TreeN.zero (omegaParentIter TreeN.zero v n)], ?_⟩
      change omegaDescend TreeN.zero
        (omegaParent TreeN.zero (omegaParentIter TreeN.zero v n))
        (w ++ [omegaIncoming TreeN.zero (omegaParentIter TreeN.zero v n)]) = v
      rw [omega_descend_append_one, omegaStep_parent]
      exact hw

/-- Parent iteration commutes with moving the starting vertex back once. -/
theorem omegaParentIter_start_parent (v : OmegaNode TreeN.zero) :
    ∀ n : TreeN,
      omegaParentIter TreeN.zero (omegaParent TreeN.zero v) n =
        omegaParentIter TreeN.zero v (TreeN.succ n) := by
  intro n
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      change omegaParent TreeN.zero
          (omegaParentIter TreeN.zero (omegaParent TreeN.zero v) n) =
        omegaParent TreeN.zero (omegaParentIter TreeN.zero v (TreeN.succ n))
      rw [ih]

/-- A parent of a vertex is itself a predecessor of that vertex in the cone order. -/
theorem omegaInCone_parent_extend
    (root v : OmegaNode TreeN.zero)
    (h : OmegaInCone TreeN.zero root (omegaParent TreeN.zero v)) :
    OmegaInCone TreeN.zero root v := by
  have hs := omega_inCone_step TreeN.zero root (omegaParent TreeN.zero v)
    (omegaIncoming TreeN.zero v) h
  rw [omegaStep_parent] at hs
  exact hs

/-- Finite, terminating search for the first ancestor of `u` containing `v`
    in its forward cone.  The search budget is explicit, never chosen
    through classical indefinite description. -/
def omegaConfluentSearch (u v : OmegaNode TreeN.zero) :
    TreeN → OmegaNode TreeN.zero
  | [] => u
  | _ :: n =>
      letI : Decidable (OmegaInCone TreeN.zero u v) := omegaConeDecidable u v
      if OmegaInCone TreeN.zero u v then u
      else omegaConfluentSearch (omegaParent TreeN.zero u) v n

/-- The search always returns an ancestor of its initial vertex. -/
theorem omegaConfluentSearch_isAncestor
    (u v : OmegaNode TreeN.zero) :
    ∀ n : TreeN, OmegaInCone TreeN.zero (omegaConfluentSearch u v n) u := by
  intro n
  induction n generalizing u with
  | nil => exact ⟨[], rfl⟩
  | cons c n ih =>
      cases c
      letI : Decidable (OmegaInCone TreeN.zero u v) := omegaConeDecidable u v
      by_cases h : OmegaInCone TreeN.zero u v
      · rw [omegaConfluentSearch, ite_eq_left h]
        exact ⟨[], rfl⟩
      · rw [omegaConfluentSearch, ite_eq_right h]
        exact omegaInCone_parent_extend
          (omegaConfluentSearch (omegaParent TreeN.zero u) v n) u
          (ih (omegaParent TreeN.zero u))

/-- If the budget reaches an ancestor of `v`, the search really finds a
    common ancestor.  This is a postcondition, not an assumed existence. -/
theorem omegaConfluentSearch_hits
    (u v : OmegaNode TreeN.zero) :
    ∀ n : TreeN,
      OmegaInCone TreeN.zero (omegaParentIter TreeN.zero u n) v →
        OmegaInCone TreeN.zero (omegaConfluentSearch u v n) v := by
  intro n
  induction n generalizing u with
  | nil =>
      intro h
      exact h
  | cons c n ih =>
      cases c
      intro hbudget
      letI : Decidable (OmegaInCone TreeN.zero u v) := omegaConeDecidable u v
      by_cases h : OmegaInCone TreeN.zero u v
      · rw [omegaConfluentSearch, ite_eq_left h]
        exact h
      · rw [omegaConfluentSearch, ite_eq_right h]
        apply ih (omegaParent TreeN.zero u)
        rw [omegaParentIter_start_parent]
        exact hbudget

/-- A common ancestor is above the search result, including when the
    supplied budget is too short to find a common ancestor. -/
theorem omegaConfluentSearch_lowest
    (u v : OmegaNode TreeN.zero) :
    ∀ n : TreeN, ∀ root : OmegaNode TreeN.zero,
      OmegaInCone TreeN.zero root u →
      OmegaInCone TreeN.zero root v →
      OmegaInCone TreeN.zero root (omegaConfluentSearch u v n) := by
  intro n
  induction n generalizing u with
  | nil =>
      intro root hu _
      exact hu
  | cons c n ih =>
      cases c
      intro root hu hv
      letI : Decidable (OmegaInCone TreeN.zero u v) := omegaConeDecidable u v
      by_cases h : OmegaInCone TreeN.zero u v
      · rw [omegaConfluentSearch, ite_eq_left h]
        exact hu
      · rw [omegaConfluentSearch, ite_eq_right h]
        have hstep : OmegaInCone TreeN.zero root
          (omegaStep TreeN.zero (omegaParent TreeN.zero u)
            (omegaIncoming TreeN.zero u)) := by
          rw [omegaStep_parent]
          exact hu
        cases omega_inCone_step_back_or_root TreeN.zero root
            (omegaParent TreeN.zero u) (omegaIncoming TreeN.zero u) hstep with
        | inl hp =>
            exact ih (omegaParent TreeN.zero u) root hp hv
        | inr he =>
            rw [omegaStep_parent] at he
            have hroot : u = root := he
            rw [hroot] at h
            exact (h hv).elim

/-- Constructive existence of a least common predecessor.  The underlying
    bounded search is a function; the bound comes from the *existing* proof
    that two primitive backward chains meet.  Nothing is chosen as a Type
    using `Classical.choice`. -/
theorem omega_confluent_exists (u v : OmegaNode TreeN.zero) :
    ∃ c : OmegaNode TreeN.zero,
      OmegaInCone TreeN.zero c u ∧
      OmegaInCone TreeN.zero c v ∧
      (∀ root : OmegaNode TreeN.zero,
        OmegaInCone TreeN.zero root u →
        OmegaInCone TreeN.zero root v →
        OmegaInCone TreeN.zero root c) := by
  obtain ⟨m, n, hmeet⟩ := omega_backward_chains_meet u v
  have hbudget : OmegaInCone TreeN.zero (omegaParentIter TreeN.zero u m) v := by
    rw [hmeet]
    exact omegaParentIter_inCone v n
  refine ⟨omegaConfluentSearch u v m,
    omegaConfluentSearch_isAncestor u v m,
    omegaConfluentSearch_hits u v m hbudget, ?_⟩
  exact omegaConfluentSearch_lowest u v m

/-- The primitive cone order is antisymmetric, by absence of forward cycles. -/
theorem omegaInCone_antisymm (u v : OmegaNode TreeN.zero)
    (huv : OmegaInCone TreeN.zero u v)
    (hvu : OmegaInCone TreeN.zero v u) : u = v := by
  obtain ⟨w, hw⟩ := huv
  obtain ⟨t, ht⟩ := hvu
  have hloop : omegaDescend TreeN.zero u (t ++ w) = u := by
    calc
      omegaDescend TreeN.zero u (t ++ w) =
          omegaDescend TreeN.zero (omegaDescend TreeN.zero u w) t :=
        (omega_descend_comp TreeN.zero u w t).symm
      _ = omegaDescend TreeN.zero v t := by rw [hw]
      _ = u := ht
  have hnil := omega_no_forward_cycle TreeN.zero u (t ++ w) hloop
  cases w with
  | nil => exact hw
  | cons c ws =>
      cases t with
      | nil => cases hnil
      | cons d ts => cases hnil

/-- The least common ancestor has a unique *vertex*, regardless of which
    finite meeting certificate was used by the bounded search. -/
theorem omega_confluent_unique (u v c d : OmegaNode TreeN.zero)
    (hc : OmegaInCone TreeN.zero c u ∧ OmegaInCone TreeN.zero c v ∧
      ∀ r, OmegaInCone TreeN.zero r u → OmegaInCone TreeN.zero r v →
        OmegaInCone TreeN.zero r c)
    (hd : OmegaInCone TreeN.zero d u ∧ OmegaInCone TreeN.zero d v ∧
      ∀ r, OmegaInCone TreeN.zero r u → OmegaInCone TreeN.zero r v →
        OmegaInCone TreeN.zero r d) : c = d := by
  exact omegaInCone_antisymm c d
    (hd.2.2 c hc.1 hc.2.1) (hc.2.2 d hd.1 hd.2.1)

end Rootless
end LocalStar
