import Rootless_Ends.H1e1BranchCutSeparation

namespace LocalStar
namespace Rootless

theorem omegaOfN_pos (n : TreeN) : (TreeZ.ofN n).pos = n := by
  cases n with
  | nil => rfl
  | cons c n => rfl

theorem omegaForwardVertex_height {axis : TreeN}
    (x : OmegaForwardRay axis) (n : TreeN) :
    omegaHeight axis (omegaForwardVertex x n) =
      omegaHeight axis x.origin + TreeZ.ofN n := by
  unfold omegaForwardVertex omegaRayVertex
  rw [omegaHeight_descend, Ray.depth_prefixAt]


theorem omegaForwardVertex_injective {axis : TreeN}
    (x : OmegaForwardRay axis) {m n : TreeN}
    (h : omegaForwardVertex x m = omegaForwardVertex x n) : m = n := by
  have hh := congrArg (omegaHeight axis) h
  rw [omegaForwardVertex_height, omegaForwardVertex_height] at hh
  exact TreeZ.ofN_injective (CRing.add_left_cancel hh)

def omegaForwardAvoidBound {axis : TreeN} (x : OmegaForwardRay axis)
    (v : OmegaNode axis) : TreeN :=
  (omegaHeight axis v + -(omegaHeight axis x.origin)).pos

theorem omegaForwardAvoidBound_ne {axis : TreeN}
    (x : OmegaForwardRay axis) (v : OmegaNode axis) (k : TreeN) :
    omegaForwardVertex x (omegaForwardAvoidBound x v + TreeN.succ k) ≠ v := by
  intro he
  have hh : omegaHeight axis x.origin +
      TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k) =
      omegaHeight axis v := by
    calc
      omegaHeight axis x.origin +
          TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k) =
          omegaHeight axis
            (omegaForwardVertex x (omegaForwardAvoidBound x v + TreeN.succ k)) :=
        (omegaForwardVertex_height x _).symm
      _ = omegaHeight axis v := congrArg (omegaHeight axis) he
  have hd : omegaHeight axis v + -(omegaHeight axis x.origin) =
      TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k) := by
    calc
      omegaHeight axis v + -(omegaHeight axis x.origin) =
          (omegaHeight axis x.origin +
              TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k)) +
            -(omegaHeight axis x.origin) := by rw [hh]
      _ = (TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k) +
              omegaHeight axis x.origin) + -(omegaHeight axis x.origin) := by
            rw [CSR.add_comm (omegaHeight axis x.origin)]
      _ = TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k) +
            (omegaHeight axis x.origin + -(omegaHeight axis x.origin)) := by
              rw [CSR.add_assoc]
      _ = TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k) + (𝟘 : TreeZ) := by
            rw [CRing.add_neg_cancel]
      _ = TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k) :=
            CSR.add_zero _
  have hp := congrArg TreeZ.pos hd
  have hbound : omegaForwardAvoidBound x v =
      omegaForwardAvoidBound x v + TreeN.succ k := by
    change omegaForwardAvoidBound x v =
      (TreeZ.ofN (omegaForwardAvoidBound x v + TreeN.succ k)).pos at hp
    rw [omegaOfN_pos] at hp
    exact hp
  have hz := TreeN.eq_zero_of_add_eq_self hbound.symm
  exact TreeN.succ_ne_zero k hz

def omegaFiniteCutBound {axis : TreeN} (x : OmegaForwardRay axis) :
    List (OmegaNode axis) → TreeN
  | [] => TreeN.zero
  | v :: vs => TreeN.succ (omegaForwardAvoidBound x v + omegaFiniteCutBound x vs)

theorem omegaFiniteCutBound_gt_mem {axis : TreeN} (x : OmegaForwardRay axis) :
    ∀ (removed : List (OmegaNode axis)) (v : OmegaNode axis),
      ListOps.InL v removed →
        TreeN.PathLT (omegaForwardAvoidBound x v) (omegaFiniteCutBound x removed) := by
  intro removed
  induction removed with
  | nil =>
      intro v hv
      exact hv.elim
  | cons head tail ih =>
      intro v hv
      change v = head ∨ ListOps.InL v tail at hv
      cases hv with
      | inl he =>
          subst v
          change TreeN.PathLT (omegaForwardAvoidBound x head)
            (TreeN.succ (omegaForwardAvoidBound x head + omegaFiniteCutBound x tail))
          have h := TreeN.lt_add_succ (omegaForwardAvoidBound x head)
            (omegaFiniteCutBound x tail)
          rw [TreeN.add_succ] at h
          exact h
      | inr ht =>
          have htail := ih v ht
          have hstep : TreeN.PathLT (omegaFiniteCutBound x tail)
              (TreeN.succ (omegaForwardAvoidBound x head + omegaFiniteCutBound x tail)) := by
            have h := TreeN.lt_add_succ (omegaFiniteCutBound x tail)
              (omegaForwardAvoidBound x head)
            rw [TreeN.add_succ,
              TreeN.add_comm (omegaFiniteCutBound x tail) (omegaForwardAvoidBound x head)] at h
            exact h
          exact TreeN.lt_trans htail hstep

theorem omegaForwardRay_eventually_avoids {axis : TreeN}
    (x : OmegaForwardRay axis) (removed : List (OmegaNode axis))
    (k : TreeN) (v : OmegaNode axis) (hv : ListOps.InL v removed) :
    omegaForwardVertex x (omegaFiniteCutBound x removed + k) ≠ v := by
  obtain ⟨t, ht⟩ := TreeN.exists_of_lt
    (omegaFiniteCutBound_gt_mem x removed v hv)
  rw [ht, TreeN.add_assoc, TreeN.succ_add]
  exact omegaForwardAvoidBound_ne x v (t + k)

theorem omegaForwardRay_tail_avoids {axis : TreeN}
    (x : OmegaForwardRay axis) (removed : List (OmegaNode axis)) (k : TreeN) :
    ¬ ListOps.InL (omegaForwardVertex x (omegaFiniteCutBound x removed + k)) removed := by
  intro hv
  exact omegaForwardRay_eventually_avoids x removed k
    (omegaForwardVertex x (omegaFiniteCutBound x removed + k)) hv rfl

theorem omegaForwardRay_tail_connected {axis : TreeN}
    (x : OmegaForwardRay axis) (removed : List (OmegaNode axis)) (k : TreeN) :
    OmegaFiniteCutReach axis removed
      (omegaForwardVertex x (omegaFiniteCutBound x removed))
      (omegaForwardVertex x (omegaFiniteCutBound x removed + k)) := by
  induction k with
  | nil =>
      have hvertex :
          omegaForwardVertex x (omegaFiniteCutBound x removed) =
          omegaForwardVertex x (omegaFiniteCutBound x removed + TreeN.zero) :=
        congrArg (omegaForwardVertex x)
          (TreeN.add_zero (omegaFiniteCutBound x removed)).symm
      have hv : ¬ ListOps.InL
          (omegaForwardVertex x (omegaFiniteCutBound x removed + TreeN.zero)) removed :=
        omegaForwardRay_tail_avoids x removed TreeN.zero
      have hr : OmegaFiniteCutReach axis removed
          (omegaForwardVertex x (omegaFiniteCutBound x removed + TreeN.zero))
          (omegaForwardVertex x (omegaFiniteCutBound x removed + TreeN.zero)) :=
        OmegaFiniteCutReach.refl _ hv
      exact Eq.mpr
        (congrArg
          (fun u : OmegaNode axis =>
            OmegaFiniteCutReach axis removed u
              (omegaForwardVertex x (omegaFiniteCutBound x removed + TreeN.zero)))
          hvertex) hr
  | cons c k ih =>
      cases c
      have hs : omegaForwardVertex x (omegaFiniteCutBound x removed + TreeN.succ k) =
          omegaStep axis (omegaForwardVertex x (omegaFiniteCutBound x removed + k))
            (x.labels (omegaFiniteCutBound x removed + k)) := by
        rw [TreeN.add_succ]
        exact omegaRayVertex_succ axis x.origin x.labels _
      have hv := omegaForwardRay_tail_avoids x removed k
      have hvnext : ¬ ListOps.InL
          (omegaStep axis (omegaForwardVertex x (omegaFiniteCutBound x removed + k))
            (x.labels (omegaFiniteCutBound x removed + k))) removed := by
        rw [← hs]
        exact omegaForwardRay_tail_avoids x removed (TreeN.succ k)
      have he : OmegaFiniteCutReach axis removed
          (omegaForwardVertex x (omegaFiniteCutBound x removed + k))
          (omegaForwardVertex x (omegaFiniteCutBound x removed + TreeN.succ k)) := by
        rw [hs]
        exact OmegaFiniteCutReach.forward _ _ hv hvnext
      exact OmegaFiniteCutReach.trans ih he

theorem omegaForwardRay_tails_connected {axis : TreeN}
    (x : OmegaForwardRay axis) (removed : List (OmegaNode axis)) (m n : TreeN) :
    OmegaFiniteCutReach axis removed
      (omegaForwardVertex x (omegaFiniteCutBound x removed + m))
      (omegaForwardVertex x (omegaFiniteCutBound x removed + n)) := by
  exact OmegaFiniteCutReach.trans
    (OmegaFiniteCutReach.reverse (omegaForwardRay_tail_connected x removed m))
    (omegaForwardRay_tail_connected x removed n)

end Rootless
end LocalStar

