import Rootless_Ends.H1e5cBackwardCutClass

namespace LocalStar
namespace Rootless

def OmegaBackwardForwardCutEq (axis : TreeN)
    (v : OmegaNode axis) (x : OmegaForwardRay axis) : Prop :=
  ∀ removed : List (OmegaNode axis),
    OmegaFiniteCutReach axis removed
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed))
      (omegaForwardVertex x (omegaFiniteCutBound x removed))

theorem omegaParentIter_succ_not_child_cone (axis : TreeN)
    (v : OmegaNode axis) (dir : TreeN) :
    ∀ n : TreeN,
      ¬ OmegaInCone axis (omegaStep axis v dir)
          (omegaParentIter axis v (TreeN.succ n)) := by
  intro n
  induction n with
  | nil =>
      intro hc
      have hp : OmegaInCone axis (omegaStep axis v dir)
          (omegaParent axis v) := by
        change OmegaInCone axis (omegaStep axis v dir)
          (omegaParent axis v) at hc
        exact hc
      have hs := omega_inCone_step axis (omegaStep axis v dir)
        (omegaParent axis v) (omegaIncoming axis v) hp
      rw [omegaStep_parent axis v] at hs
      exact omega_not_inCone_child_parent axis v dir hs
  | cons c n ih =>
      cases c
      intro hc
      have hp : OmegaInCone axis (omegaStep axis v dir)
          (omegaParentIter axis v (TreeN.succ (TreeN.succ n))) := by
        change OmegaInCone axis (omegaStep axis v dir)
          (omegaParentIter axis v (TreeN.succ (TreeN.succ n))) at hc
        exact hc
      have hs := omega_inCone_step axis (omegaStep axis v dir)
        (omegaParentIter axis v (TreeN.succ (TreeN.succ n)))
        (omegaIncoming axis (omegaParentIter axis v (TreeN.succ n))) hp
      rw [omegaParentIter_primitive_edge axis v (TreeN.succ n)] at hs
      exact ih hs

theorem omegaBackwardForwardCutEq_impossible_of_backwardCutEq
    (axis : TreeN) (v : OmegaNode axis) (x : OmegaForwardRay axis)
    (hback : OmegaBackwardCutEq axis v x.origin) :
    ¬ OmegaBackwardForwardCutEq axis v x := by
  intro hboth
  let removed : List (OmegaNode axis) := [x.origin]
  have hbackreach : OmegaFiniteCutReach axis removed
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed))
      (omegaParentIter axis x.origin
        (omegaBackwardFiniteCutBound axis x.origin removed)) :=
    hback removed
  have hbase : OmegaFiniteCutReach axis removed
      (omegaParentIter axis x.origin
        (omegaBackwardFiniteCutBound axis x.origin removed))
      (omegaForwardVertex x (omegaFiniteCutBound x removed)) :=
    OmegaFiniteCutReach.trans
      (OmegaFiniteCutReach.reverse hbackreach) (hboth removed)
  have hlate : OmegaFiniteCutReach axis removed
      (omegaParentIter axis x.origin
        (omegaBackwardFiniteCutBound axis x.origin removed + TreeN.succ TreeN.zero))
      (omegaForwardVertex x
        (omegaFiniteCutBound x removed + TreeN.succ TreeN.zero)) :=
    OmegaFiniteCutReach.trans
      (OmegaFiniteCutReach.reverse
        (omegaBackwardRay_tail_connected axis x.origin removed
          (TreeN.succ TreeN.zero)))
      (OmegaFiniteCutReach.trans hbase
        (omegaForwardRay_tail_connected x removed (TreeN.succ TreeN.zero)))
  have hforward : OmegaInCone axis
      (omegaStep axis x.origin (x.labels TreeN.zero))
      (omegaForwardVertex x
        (omegaFiniteCutBound x removed + TreeN.succ TreeN.zero)) := by
    change OmegaInCone axis
      (omegaStep axis x.origin (x.labels TreeN.zero))
      (omegaRayVertex axis x.origin x.labels
        (omegaFiniteCutBound x removed + TreeN.succ TreeN.zero))
    have heq : omegaFiniteCutBound x removed + TreeN.succ TreeN.zero =
        TreeN.succ (omegaFiniteCutBound x removed) := by
      rw [TreeN.add_succ, TreeN.add_zero]
    rw [heq]
    exact omegaRayVertex_first_cone axis x.origin x.labels
      (omegaFiniteCutBound x removed)
  have hbackcone : OmegaInCone axis
      (omegaStep axis x.origin (x.labels TreeN.zero))
      (omegaParentIter axis x.origin
        (omegaBackwardFiniteCutBound axis x.origin removed + TreeN.succ TreeN.zero)) :=
    (omegaFiniteCutReach_childCone_iff axis removed x.origin
      (x.labels TreeN.zero) (Or.inl rfl) hlate).mpr hforward
  have hnot : ¬ OmegaInCone axis
      (omegaStep axis x.origin (x.labels TreeN.zero))
      (omegaParentIter axis x.origin
        (TreeN.succ (omegaBackwardFiniteCutBound axis x.origin removed))) :=
    omegaParentIter_succ_not_child_cone axis x.origin
      (x.labels TreeN.zero) (omegaBackwardFiniteCutBound axis x.origin removed)
  have heq : omegaBackwardFiniteCutBound axis x.origin removed +
      TreeN.succ TreeN.zero =
        TreeN.succ (omegaBackwardFiniteCutBound axis x.origin removed) := by
    rw [TreeN.add_succ, TreeN.add_zero]
  apply hnot
  rw [← heq]
  exact hbackcone

theorem omegaBackwardForwardCutEq_impossible
    (v : OmegaNode TreeN.zero) (x : OmegaForwardRay TreeN.zero) :
    ¬ OmegaBackwardForwardCutEq TreeN.zero v x := by
  exact omegaBackwardForwardCutEq_impossible_of_backwardCutEq
    TreeN.zero v x (omega_backwardCutEq_all v x.origin)

end Rootless
end LocalStar

