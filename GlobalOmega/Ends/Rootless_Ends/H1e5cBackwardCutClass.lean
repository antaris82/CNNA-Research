import Rootless_Ends.H1e5bBackwardFiniteCutEscape

namespace LocalStar
namespace Rootless

theorem omegaParentIter_add (axis : TreeN) (v : OmegaNode axis)
    (m n : TreeN) :
    omegaParentIter axis v (m + n) =
      omegaParentIter axis (omegaParentIter axis v m) n := by
  induction n with
  | nil =>
      calc
        omegaParentIter axis v (m + TreeN.zero) =
            omegaParentIter axis v m := by rw [TreeN.add_zero]
        _ = omegaParentIter axis (omegaParentIter axis v m) TreeN.zero := rfl
  | cons c n ih =>
      cases c
      calc
        omegaParentIter axis v (m + TreeN.succ n) =
            omegaParent axis (omegaParentIter axis v (m + n)) := by
              rw [TreeN.add_succ]
              rfl
        _ = omegaParent axis
            (omegaParentIter axis (omegaParentIter axis v m) n) :=
              congrArg (omegaParent axis) ih
        _ = omegaParentIter axis (omegaParentIter axis v m)
            (TreeN.succ n) := rfl

theorem omega_backward_chains_aligned (u v : OmegaNode TreeN.zero) :
    ∃ m n : TreeN, ∀ k : TreeN,
      omegaParentIter TreeN.zero u (m + k) =
        omegaParentIter TreeN.zero v (n + k) := by
  obtain ⟨m, n, ht⟩ := omega_backward_chains_common_tail u v
  refine ⟨m, n, ?_⟩
  intro k
  calc
    omegaParentIter TreeN.zero u (m + k) =
        omegaParentIter TreeN.zero (omegaParentIter TreeN.zero u m) k :=
          omegaParentIter_add TreeN.zero u m k
    _ = omegaParentIter TreeN.zero (omegaParentIter TreeN.zero v n) k := ht k
    _ = omegaParentIter TreeN.zero v (n + k) :=
      (omegaParentIter_add TreeN.zero v n k).symm

def OmegaBackwardCutEq (axis : TreeN) (u v : OmegaNode axis) : Prop :=
  ∀ removed : List (OmegaNode axis),
    OmegaFiniteCutReach axis removed
      (omegaParentIter axis u (omegaBackwardFiniteCutBound axis u removed))
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed))

theorem omegaBackwardCutEq_refl (axis : TreeN) (u : OmegaNode axis) :
    OmegaBackwardCutEq axis u u := by
  intro removed
  have h := omegaFiniteCutReach_avoids axis removed
    (omegaBackwardRay_tail_connected axis u removed TreeN.zero)
  exact OmegaFiniteCutReach.refl _ h.1

theorem omegaBackwardCutEq_symm (axis : TreeN) (u v : OmegaNode axis)
    (h : OmegaBackwardCutEq axis u v) :
    OmegaBackwardCutEq axis v u := by
  intro removed
  exact OmegaFiniteCutReach.reverse (h removed)

theorem omegaBackwardCutEq_trans (axis : TreeN)
    (u v w : OmegaNode axis)
    (huv : OmegaBackwardCutEq axis u v)
    (hvw : OmegaBackwardCutEq axis v w) :
    OmegaBackwardCutEq axis u w := by
  intro removed
  exact OmegaFiniteCutReach.trans (huv removed) (hvw removed)

theorem omegaBackwardCutEq_tails (axis : TreeN)
    (u v : OmegaNode axis) (h : OmegaBackwardCutEq axis u v)
    (removed : List (OmegaNode axis)) (k l : TreeN) :
    OmegaFiniteCutReach axis removed
      (omegaParentIter axis u (omegaBackwardFiniteCutBound axis u removed + k))
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + l)) := by
  exact OmegaFiniteCutReach.trans
    (OmegaFiniteCutReach.trans
      (OmegaFiniteCutReach.reverse (omegaBackwardRay_tail_connected axis u removed k))
      (h removed))
    (omegaBackwardRay_tail_connected axis v removed l)

theorem omega_backwardCutEq_all
    (u v : OmegaNode TreeN.zero) :
    OmegaBackwardCutEq TreeN.zero u v := by
  obtain ⟨m, n, ht⟩ := omega_backward_chains_aligned u v
  intro removed
  let bu : TreeN := omegaBackwardFiniteCutBound TreeN.zero u removed
  let bv : TreeN := omegaBackwardFiniteCutBound TreeN.zero v removed
  have hu : OmegaFiniteCutReach TreeN.zero removed
      (omegaParentIter TreeN.zero u bu)
      (omegaParentIter TreeN.zero u (bu + (m + bv))) :=
    omegaBackwardRay_tail_connected TreeN.zero u removed (m + bv)
  have hv : OmegaFiniteCutReach TreeN.zero removed
      (omegaParentIter TreeN.zero v bv)
      (omegaParentIter TreeN.zero v (bv + (n + bu))) :=
    omegaBackwardRay_tail_connected TreeN.zero v removed (n + bu)
  have hbu : bu + (m + bv) = m + (bu + bv) :=
    TreeN.add_left_comm bu m bv
  have hbv : bv + (n + bu) = n + (bu + bv) := by
    calc
      bv + (n + bu) = n + (bv + bu) := TreeN.add_left_comm bv n bu
      _ = n + (bu + bv) :=
        congrArg (fun t : TreeN => n + t) (TreeN.add_comm bv bu)
  have hbridge : omegaParentIter TreeN.zero u (bu + (m + bv)) =
      omegaParentIter TreeN.zero v (bv + (n + bu)) := by
    calc
      omegaParentIter TreeN.zero u (bu + (m + bv)) =
          omegaParentIter TreeN.zero u (m + (bu + bv)) :=
            congrArg (omegaParentIter TreeN.zero u) hbu
      _ = omegaParentIter TreeN.zero v (n + (bu + bv)) := ht (bu + bv)
      _ = omegaParentIter TreeN.zero v (bv + (n + bu)) :=
        (congrArg (omegaParentIter TreeN.zero v) hbv).symm
  have htransport : OmegaFiniteCutReach TreeN.zero removed
      (omegaParentIter TreeN.zero u bu)
      (omegaParentIter TreeN.zero v (bv + (n + bu))) :=
    Eq.mp
      (congrArg
        (fun w : OmegaNode TreeN.zero =>
          OmegaFiniteCutReach TreeN.zero removed
            (omegaParentIter TreeN.zero u bu) w)
        hbridge)
      hu
  exact OmegaFiniteCutReach.trans htransport (OmegaFiniteCutReach.reverse hv)

theorem omega_backwardCutEq_all_tails (u v : OmegaNode TreeN.zero)
    (removed : List (OmegaNode TreeN.zero)) (k l : TreeN) :
    OmegaFiniteCutReach TreeN.zero removed
      (omegaParentIter TreeN.zero u (omegaBackwardFiniteCutBound TreeN.zero u removed + k))
      (omegaParentIter TreeN.zero v (omegaBackwardFiniteCutBound TreeN.zero v removed + l)) := by
  exact omegaBackwardCutEq_tails TreeN.zero u v
    (omega_backwardCutEq_all u v) removed k l

end Rootless
end LocalStar

