import Rootless_Global.G30ConfluentSearch
import Rootless_Ends.H1e5cBackwardCutClass

open ListOps

namespace LocalStar
namespace Rootless

/-- An explicit number of primitive parent steps from a node to a spine
    position at or below its own spine base. -/
def omegaStepsToLowerSpine (x : TreeZ) : OmegaNode TreeN.zero → TreeN
  | .spine z => (z + -x).pos
  | .side z _ _ w => TreeN.succ (Word.depth w) + (z + -x).pos

/-- The spine case is a concrete inverse to a finite run of spine steps. -/
theorem omegaParentIter_spine_at_lower
    (x z : TreeZ) (h : TreeZ.LE x z) :
    omegaParentIter TreeN.zero (OmegaNode.spine z) ((z + -x).pos) =
      OmegaNode.spine x := by
  let n : TreeN := (z + -x).pos
  have hn : z + -x = TreeZ.ofN n := TreeZ.nonNeg_eq h
  have hc : x + (z + -x) = z := by
    calc
      x + (z + -x) = x + (-x + z) := by
        rw [TreeZ.add_comm' z (-x)]
      _ = (x + -x) + z := (TreeZ.add_assoc' x (-x) z).symm
      _ = (-x + x) + z := by rw [TreeZ.add_comm' x (-x)]
      _ = TreeZ.zeroZ + z := by rw [TreeZ.neg_add_cancel']
      _ = z := TreeZ.zero_add' z
  have hd : omegaDescend TreeN.zero (OmegaNode.spine x)
      (Word.rep TreeN.zero n) = OmegaNode.spine z := by
    rw [omega_spine_repeat, ← hn, hc]
  have hp := omegaParentIter_descend TreeN.zero
    (OmegaNode.spine x) (Word.rep TreeN.zero n)
  rw [hd, Word.depth_rep] at hp
  exact hp

/-- Each finite side address reaches its attachment spine after exactly
    the address length plus the side-entry edge. -/
theorem omegaParentIter_side_at_base
    (z : TreeZ) (d : TreeN) (hd : d ≠ TreeN.zero)
    (w : Word TreeN) :
    omegaParentIter TreeN.zero (OmegaNode.side z d hd w)
      (TreeN.succ (Word.depth w)) = OmegaNode.spine z := by
  have hlen : Word.depth (w ++ [d]) = TreeN.succ (Word.depth w) := by
    induction w with
    | nil => rfl
    | cons c w ih =>
        change TreeN.succ (Word.depth (w ++ [d])) =
          TreeN.succ (TreeN.succ (Word.depth w))
        exact congrArg TreeN.succ ih
  have hp := omegaParentIter_descend TreeN.zero
    (OmegaNode.spine z) (w ++ [d])
  rw [omega_side_from_spine z d hd w, hlen] at hp
  exact hp

/-- The numeric bound is obtained solely from the constructor data of Ω.
    No existential witness or classical choice is needed to compute it. -/
theorem omegaStepsToLowerSpine_correct (x : TreeZ)
    (v : OmegaNode TreeN.zero) (h : TreeZ.LE x (omegaBase v)) :
    omegaParentIter TreeN.zero v (omegaStepsToLowerSpine x v) =
      OmegaNode.spine x := by
  cases v with
  | spine z =>
      exact omegaParentIter_spine_at_lower x z h
  | side z d hd w =>
      change omegaParentIter TreeN.zero (OmegaNode.side z d hd w)
        (TreeN.succ (Word.depth w) + (z + -x).pos) =
          OmegaNode.spine x
      rw [omegaParentIter_add,
        omegaParentIter_side_at_base z d hd w]
      exact omegaParentIter_spine_at_lower x z h

/-- The lower of the two intrinsic spine bases is a common backward target. -/
def omegaSharedSpineLevel (u v : OmegaNode TreeN.zero) : TreeZ :=
  omegaMinZ (omegaBase u) (omegaBase v)

def omegaComputableConfluentBudget (u v : OmegaNode TreeN.zero) : TreeN :=
  omegaStepsToLowerSpine (omegaSharedSpineLevel u v) u

/-- A proof that the *computed* budget reaches the other vertex's cone. -/
theorem omegaComputableConfluentBudget_hits (u v : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero
      (omegaParentIter TreeN.zero u (omegaComputableConfluentBudget u v)) v := by
  have hu : TreeZ.LE (omegaSharedSpineLevel u v) (omegaBase u) :=
    omegaMinZ_le_left (omegaBase u) (omegaBase v)
  have hv : TreeZ.LE (omegaSharedSpineLevel u v) (omegaBase v) :=
    omegaMinZ_le_right (omegaBase u) (omegaBase v)
  rw [omegaComputableConfluentBudget,
    omegaStepsToLowerSpine_correct (omegaSharedSpineLevel u v) u hu]
  exact omega_from_lower_spine (omegaSharedSpineLevel u v) v hv

/-- Total computable confluent vertex, with no externally supplied budget. -/
def omegaComputedConfluent (u v : OmegaNode TreeN.zero) :
    OmegaNode TreeN.zero :=
  omegaConfluentSearch u v (omegaComputableConfluentBudget u v)

/-- The computed node has the complete primitive least-common-ancestor property. -/
theorem omegaComputedConfluent_spec (u v : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero (omegaComputedConfluent u v) u ∧
    OmegaInCone TreeN.zero (omegaComputedConfluent u v) v ∧
    (∀ root : OmegaNode TreeN.zero,
      OmegaInCone TreeN.zero root u →
      OmegaInCone TreeN.zero root v →
      OmegaInCone TreeN.zero root (omegaComputedConfluent u v)) := by
  refine ⟨omegaConfluentSearch_isAncestor u v _, ?_, ?_⟩
  · exact omegaConfluentSearch_hits u v _
      (omegaComputableConfluentBudget_hits u v)
  · exact omegaConfluentSearch_lowest u v _

end Rootless
end LocalStar
