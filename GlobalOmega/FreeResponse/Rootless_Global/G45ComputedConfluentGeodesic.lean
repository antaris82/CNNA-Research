import Rootless_Global.G44ComputableConfluentBudget
import Rootless_Global.G31ConfluentOrderedPath

open ListOps

namespace LocalStar
namespace Rootless

/-- Depth travelled by the terminating confluent search.  The countdown
    uses an explicit TreeN, and the branch test is the decidable cone order. -/
def omegaConfluentSearchDepth (u v : OmegaNode TreeN.zero) : TreeN → TreeN
  | [] => TreeN.zero
  | _ :: n =>
      letI : Decidable (OmegaInCone TreeN.zero u v) := omegaConeDecidable u v
      if OmegaInCone TreeN.zero u v then TreeN.zero
      else TreeN.succ (omegaConfluentSearchDepth (omegaParent TreeN.zero u) v n)

/-- The explicit step count is an exact certificate of the search vertex,
    not merely a bound on an existential ancestor. -/
theorem omegaConfluentSearchDepth_correct (u v : OmegaNode TreeN.zero) :
    ∀ n : TreeN,
      omegaParentIter TreeN.zero u (omegaConfluentSearchDepth u v n) =
        omegaConfluentSearch u v n := by
  intro n
  induction n generalizing u with
  | nil => rfl
  | cons c n ih =>
      cases c
      letI : Decidable (OmegaInCone TreeN.zero u v) := omegaConeDecidable u v
      by_cases h : OmegaInCone TreeN.zero u v
      · rw [omegaConfluentSearchDepth, omegaConfluentSearch, ite_eq_left h, ite_eq_left h]
        rfl
      · rw [omegaConfluentSearchDepth, omegaConfluentSearch, ite_eq_right h, ite_eq_right h]
        change omegaParentIter TreeN.zero u
            (TreeN.succ (omegaConfluentSearchDepth
              (omegaParent TreeN.zero u) v n)) =
          omegaConfluentSearch (omegaParent TreeN.zero u) v n
        rw [← omegaParentIter_start_parent]
        exact ih (omegaParent TreeN.zero u)

/-- Fully executable parent-chain distance from a vertex to its confluent. -/
def omegaComputedConfluentDepth (u v : OmegaNode TreeN.zero) : TreeN :=
  omegaConfluentSearchDepth u v (omegaComputableConfluentBudget u v)

theorem omegaComputedConfluentDepth_correct (u v : OmegaNode TreeN.zero) :
    omegaParentIter TreeN.zero u (omegaComputedConfluentDepth u v) =
      omegaComputedConfluent u v := by
  exact omegaConfluentSearchDepth_correct u v _

/-- Symmetry of the computed confluent follows from the primitive order,
    rather than equality of search budgets (which may differ). -/
theorem omegaComputedConfluent_symmetric (u v : OmegaNode TreeN.zero) :
    omegaComputedConfluent u v = omegaComputedConfluent v u := by
  have hp := omegaComputedConfluent_spec u v
  have hq := omegaComputedConfluent_spec v u
  apply omega_confluent_unique u v _ _ hp
  exact ⟨hq.2.1, hq.1, fun root hu hv => hq.2.2 root hv hu⟩

/-- A total, concrete, primitive geodesic certificate for ANY two nodes.
    No classical choice and no supplied search budget appears in this data. -/
def omegaComputedConfluentPath (u v : OmegaNode TreeN.zero) :
    OmegaConfluentPath u v := by
  refine {
    meet := omegaComputedConfluent u v
    leftLength := omegaComputedConfluentDepth u v
    rightLength := omegaComputedConfluentDepth v u
    leftAt := omegaComputedConfluentDepth_correct u v
    rightAt := ?_
    minimal := ?_ }
  · exact (omegaComputedConfluentDepth_correct v u).trans
      (omegaComputedConfluent_symmetric u v).symm
  · exact (omegaComputedConfluent_spec u v).2.2

/-- Computable intrinsic distance: the length of the totally constructed
    two-arm geodesic. Its equality with certified lengths is derived. -/
def omegaComputedDistance (u v : OmegaNode TreeN.zero) : TreeN :=
  omegaConfluentDistance (omegaComputedConfluentPath u v)

theorem omegaComputedDistance_certificateIndependent
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v) :
    omegaComputedDistance u v = omegaConfluentDistance p := by
  exact omegaConfluentDistance_unique u v (omegaComputedConfluentPath u v) p

end Rootless
end LocalStar
