import Rootless_Ends.H1e5aBackwardRaySimple

namespace LocalStar
namespace Rootless

def omegaBackwardAvoidBound (axis : TreeN) (v w : OmegaNode axis) : TreeN :=
  (omegaHeight axis v + -(omegaHeight axis w)).pos

theorem omegaBackwardAvoidBound_ne (axis : TreeN)
    (v w : OmegaNode axis) (k : TreeN) :
    omegaParentIter axis v (omegaBackwardAvoidBound axis v w + TreeN.succ k) ≠ w := by
  intro he
  have hh : omegaHeight axis w +
      TreeZ.ofN (omegaBackwardAvoidBound axis v w + TreeN.succ k) =
      omegaHeight axis v := by
    have hp := omegaHeight_parentIter axis v
      (omegaBackwardAvoidBound axis v w + TreeN.succ k)
    rw [he] at hp
    exact hp
  have hd : omegaHeight axis v + -(omegaHeight axis w) =
      TreeZ.ofN (omegaBackwardAvoidBound axis v w + TreeN.succ k) := by
    calc
      omegaHeight axis v + -(omegaHeight axis w) =
          (omegaHeight axis w +
              TreeZ.ofN (omegaBackwardAvoidBound axis v w + TreeN.succ k)) +
            -(omegaHeight axis w) := by rw [hh]
      _ = (TreeZ.ofN (omegaBackwardAvoidBound axis v w + TreeN.succ k) +
              omegaHeight axis w) + -(omegaHeight axis w) := by
            rw [CSR.add_comm (omegaHeight axis w)]
      _ = TreeZ.ofN (omegaBackwardAvoidBound axis v w + TreeN.succ k) +
            (omegaHeight axis w + -(omegaHeight axis w)) := by
              rw [CSR.add_assoc]
      _ = TreeZ.ofN (omegaBackwardAvoidBound axis v w + TreeN.succ k) +
            (𝟘 : TreeZ) := by rw [CRing.add_neg_cancel]
      _ = TreeZ.ofN (omegaBackwardAvoidBound axis v w + TreeN.succ k) :=
            CSR.add_zero _
  have hp := congrArg TreeZ.pos hd
  have hbound : omegaBackwardAvoidBound axis v w =
      omegaBackwardAvoidBound axis v w + TreeN.succ k := by
    change omegaBackwardAvoidBound axis v w =
      (TreeZ.ofN (omegaBackwardAvoidBound axis v w + TreeN.succ k)).pos at hp
    rw [omegaOfN_pos] at hp
    exact hp
  have hz := TreeN.eq_zero_of_add_eq_self hbound.symm
  exact TreeN.succ_ne_zero k hz

def omegaBackwardFiniteCutBound (axis : TreeN) (v : OmegaNode axis) :
    List (OmegaNode axis) → TreeN
  | [] => TreeN.zero
  | w :: ws => TreeN.succ
      (omegaBackwardAvoidBound axis v w + omegaBackwardFiniteCutBound axis v ws)

theorem omegaBackwardFiniteCutBound_gt_mem (axis : TreeN) (v : OmegaNode axis) :
    ∀ (removed : List (OmegaNode axis)) (w : OmegaNode axis),
      ListOps.InL w removed →
        TreeN.PathLT (omegaBackwardAvoidBound axis v w)
          (omegaBackwardFiniteCutBound axis v removed) := by
  intro removed
  induction removed with
  | nil =>
      intro w hw
      exact hw.elim
  | cons head tail ih =>
      intro w hw
      change w = head ∨ ListOps.InL w tail at hw
      cases hw with
      | inl he =>
          subst w
          change TreeN.PathLT (omegaBackwardAvoidBound axis v head)
            (TreeN.succ (omegaBackwardAvoidBound axis v head +
              omegaBackwardFiniteCutBound axis v tail))
          have h := TreeN.lt_add_succ (omegaBackwardAvoidBound axis v head)
            (omegaBackwardFiniteCutBound axis v tail)
          rw [TreeN.add_succ] at h
          exact h
      | inr ht =>
          have htail := ih w ht
          have hstep : TreeN.PathLT (omegaBackwardFiniteCutBound axis v tail)
              (TreeN.succ (omegaBackwardAvoidBound axis v head +
                omegaBackwardFiniteCutBound axis v tail)) := by
            have h := TreeN.lt_add_succ (omegaBackwardFiniteCutBound axis v tail)
              (omegaBackwardAvoidBound axis v head)
            rw [TreeN.add_succ,
              TreeN.add_comm (omegaBackwardFiniteCutBound axis v tail)
                (omegaBackwardAvoidBound axis v head)] at h
            exact h
          exact TreeN.lt_trans htail hstep

theorem omegaBackwardRay_eventually_avoids (axis : TreeN)
    (v : OmegaNode axis) (removed : List (OmegaNode axis))
    (k : TreeN) (w : OmegaNode axis) (hw : ListOps.InL w removed) :
    omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + k) ≠ w := by
  obtain ⟨t, ht⟩ := TreeN.exists_of_lt
    (omegaBackwardFiniteCutBound_gt_mem axis v removed w hw)
  rw [ht, TreeN.add_assoc, TreeN.succ_add]
  exact omegaBackwardAvoidBound_ne axis v w (t + k)

theorem omegaBackwardRay_tail_avoids (axis : TreeN)
    (v : OmegaNode axis) (removed : List (OmegaNode axis)) (k : TreeN) :
    ¬ ListOps.InL
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + k)) removed := by
  intro hw
  exact omegaBackwardRay_eventually_avoids axis v removed k
    (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + k)) hw rfl

theorem omegaBackwardRay_tail_connected (axis : TreeN)
    (v : OmegaNode axis) (removed : List (OmegaNode axis)) (k : TreeN) :
    OmegaFiniteCutReach axis removed
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed))
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + k)) := by
  induction k with
  | nil =>
      have hvertex :
          omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed) =
          omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + TreeN.zero) :=
        congrArg (omegaParentIter axis v)
          (TreeN.add_zero (omegaBackwardFiniteCutBound axis v removed)).symm
      have hv : ¬ ListOps.InL
          (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + TreeN.zero)) removed :=
        omegaBackwardRay_tail_avoids axis v removed TreeN.zero
      have hr : OmegaFiniteCutReach axis removed
          (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + TreeN.zero))
          (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + TreeN.zero)) :=
        OmegaFiniteCutReach.refl _ hv
      exact Eq.mpr
        (congrArg
          (fun u : OmegaNode axis =>
            OmegaFiniteCutReach axis removed u
              (omegaParentIter axis v
                (omegaBackwardFiniteCutBound axis v removed + TreeN.zero)))
          hvertex) hr
  | cons c k ih =>
      cases c
      have hs :
          omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + TreeN.succ k) =
          omegaParentIter axis v (TreeN.succ (omegaBackwardFiniteCutBound axis v removed + k)) := by
        rw [TreeN.add_succ]
      have hv := omegaBackwardRay_tail_avoids axis v removed k
      have hvnext : ¬ ListOps.InL
          (omegaParentIter axis v
            (TreeN.succ (omegaBackwardFiniteCutBound axis v removed + k))) removed := by
        rw [← hs]
        exact omegaBackwardRay_tail_avoids axis v removed (TreeN.succ k)
      have he : OmegaFiniteCutReach axis removed
          (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + k))
          (omegaParentIter axis v
            (omegaBackwardFiniteCutBound axis v removed + TreeN.succ k)) := by
        rw [hs]
        have hstep := omegaParentIter_primitive_edge axis v
          (omegaBackwardFiniteCutBound axis v removed + k)
        have hforward : OmegaFiniteCutReach axis removed
            (omegaParentIter axis v
              (TreeN.succ (omegaBackwardFiniteCutBound axis v removed + k)))
            (omegaStep axis
              (omegaParentIter axis v
                (TreeN.succ (omegaBackwardFiniteCutBound axis v removed + k)))
              (omegaIncoming axis
                (omegaParentIter axis v
                  (omegaBackwardFiniteCutBound axis v removed + k)))) := by
          exact OmegaFiniteCutReach.forward _ _ hvnext (by
            rw [hstep]
            exact hv)
        rw [hstep] at hforward
        exact OmegaFiniteCutReach.reverse hforward
      exact OmegaFiniteCutReach.trans ih he

theorem omegaBackwardRay_tails_connected (axis : TreeN)
    (v : OmegaNode axis) (removed : List (OmegaNode axis)) (m n : TreeN) :
    OmegaFiniteCutReach axis removed
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + m))
      (omegaParentIter axis v (omegaBackwardFiniteCutBound axis v removed + n)) := by
  exact OmegaFiniteCutReach.trans
    (OmegaFiniteCutReach.reverse (omegaBackwardRay_tail_connected axis v removed m))
    (omegaBackwardRay_tail_connected axis v removed n)

end Rootless
end LocalStar

