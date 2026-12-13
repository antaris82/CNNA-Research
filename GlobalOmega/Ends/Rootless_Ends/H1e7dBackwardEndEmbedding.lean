import Rootless_Ends.H1e7cForwardEndEmbedding
import Rootless_Ends.H1e5dBackwardForwardSeparation

namespace LocalStar
namespace Rootless

theorem omegaCertifiedBackwardCutEq_of_backwardCutEq {axis : TreeN}
    (u v : OmegaNode axis) (h : OmegaBackwardCutEq axis u v) :
    OmegaCertifiedCutEq (omegaCertifiedBackwardRay axis u)
      (omegaCertifiedBackwardRay axis v) := by
  intro removed
  let bu : TreeN := omegaBackwardFiniteCutBound axis u removed
  let bv : TreeN := omegaBackwardFiniteCutBound axis v removed
  refine ⟨bu + bv, ?_⟩
  intro k l
  change OmegaFiniteCutReach axis removed
    (omegaParentIter axis u ((bu + bv) + k))
    (omegaParentIter axis v ((bu + bv) + l))
  have hmid : OmegaFiniteCutReach axis removed
      (omegaParentIter axis u (bu + (bv + k)))
      (omegaParentIter axis v (bv + (bu + l))) :=
    omegaBackwardCutEq_tails axis u v h removed (bv + k) (bu + l)
  have hleft : (bu + bv) + k = bu + (bv + k) :=
    TreeN.add_assoc bu bv k
  have hright : (bu + bv) + l = bv + (bu + l) := by
    calc
      (bu + bv) + l = bu + (bv + l) := TreeN.add_assoc bu bv l
      _ = bv + (bu + l) := TreeN.add_left_comm bu bv l
  exact hleft.symm ▸ hright.symm ▸ hmid

theorem omegaBackwardCutEq_of_certifiedBackwardCutEq {axis : TreeN}
    (u v : OmegaNode axis)
    (h : OmegaCertifiedCutEq (omegaCertifiedBackwardRay axis u)
      (omegaCertifiedBackwardRay axis v)) :
    OmegaBackwardCutEq axis u v := by
  intro removed
  obtain ⟨bound, hbound⟩ := h removed
  let bu : TreeN := omegaBackwardFiniteCutBound axis u removed
  let bv : TreeN := omegaBackwardFiniteCutBound axis v removed
  have hu : OmegaFiniteCutReach axis removed
      (omegaParentIter axis u bu)
      (omegaParentIter axis u (bu + bound)) :=
    omegaBackwardRay_tail_connected axis u removed bound
  have hv : OmegaFiniteCutReach axis removed
      (omegaParentIter axis v bv)
      (omegaParentIter axis v (bv + bound)) :=
    omegaBackwardRay_tail_connected axis v removed bound
  have hmid : OmegaFiniteCutReach axis removed
      (omegaParentIter axis u (bu + bound))
      (omegaParentIter axis v (bv + bound)) := by
    have hr := hbound bu bv
    change OmegaFiniteCutReach axis removed
      (omegaParentIter axis u (bound + bu))
      (omegaParentIter axis v (bound + bv)) at hr
    rw [TreeN.add_comm bound bu, TreeN.add_comm bound bv] at hr
    exact hr
  exact OmegaFiniteCutReach.trans hu
    (OmegaFiniteCutReach.trans hmid (OmegaFiniteCutReach.reverse hv))

theorem omegaCertifiedBackwardCutEq_iff_backwardCutEq {axis : TreeN}
    (u v : OmegaNode axis) :
    OmegaCertifiedCutEq (omegaCertifiedBackwardRay axis u)
      (omegaCertifiedBackwardRay axis v) ↔ OmegaBackwardCutEq axis u v := by
  constructor
  · intro h
    exact omegaBackwardCutEq_of_certifiedBackwardCutEq u v h
  · intro h
    exact omegaCertifiedBackwardCutEq_of_backwardCutEq u v h

def omegaCertifiedBackwardEndOf (axis : TreeN) (v : OmegaNode axis) :
    OmegaCertifiedRayEnd axis :=
  omegaCertifiedRayEndOf (omegaCertifiedBackwardRay axis v)

theorem omegaCertifiedBackwardEnd_eq_iff_backwardCutEq {axis : TreeN}
    (u v : OmegaNode axis) :
    omegaCertifiedBackwardEndOf axis u = omegaCertifiedBackwardEndOf axis v ↔
      OmegaBackwardCutEq axis u v := by
  exact (omegaCertifiedRayEnd_eq_iff
    (omegaCertifiedBackwardRay axis u) (omegaCertifiedBackwardRay axis v)).trans
      (omegaCertifiedBackwardCutEq_iff_backwardCutEq u v)

theorem omegaCertifiedBackwardEnd_all
    (u v : OmegaNode TreeN.zero) :
    omegaCertifiedBackwardEndOf TreeN.zero u =
      omegaCertifiedBackwardEndOf TreeN.zero v := by
  exact (omegaCertifiedBackwardEnd_eq_iff_backwardCutEq u v).mpr
    (omega_backwardCutEq_all u v)

theorem omegaBackwardForwardCutEq_of_certifiedCutEq {axis : TreeN}
    (v : OmegaNode axis) (x : OmegaForwardRay axis)
    (h : OmegaCertifiedCutEq (omegaCertifiedBackwardRay axis v)
      (omegaCertifiedForwardRay x)) :
    OmegaBackwardForwardCutEq axis v x := by
  intro removed
  obtain ⟨bound, hbound⟩ := h removed
  let bv : TreeN := omegaBackwardFiniteCutBound axis v removed
  let bx : TreeN := omegaFiniteCutBound x removed
  have hv : OmegaFiniteCutReach axis removed
      (omegaParentIter axis v bv)
      (omegaParentIter axis v (bv + bound)) :=
    omegaBackwardRay_tail_connected axis v removed bound
  have hx : OmegaFiniteCutReach axis removed
      (omegaForwardVertex x bx)
      (omegaForwardVertex x (bx + bound)) :=
    omegaForwardRay_tail_connected x removed bound
  have hmid : OmegaFiniteCutReach axis removed
      (omegaParentIter axis v (bv + bound))
      (omegaForwardVertex x (bx + bound)) := by
    have hr := hbound bv bx
    change OmegaFiniteCutReach axis removed
      (omegaParentIter axis v (bound + bv))
      (omegaForwardVertex x (bound + bx)) at hr
    rw [TreeN.add_comm bound bv, TreeN.add_comm bound bx] at hr
    exact hr
  exact OmegaFiniteCutReach.trans hv
    (OmegaFiniteCutReach.trans hmid (OmegaFiniteCutReach.reverse hx))

theorem omegaCertifiedBackwardEnd_ne_forward
    (v : OmegaNode TreeN.zero) (x : OmegaForwardRay TreeN.zero) :
    omegaCertifiedBackwardEndOf TreeN.zero v ≠
      omegaForwardEndIntoCertified (omegaForwardEndOf x) := by
  intro h
  rw [omegaForwardEndIntoCertified_mk] at h
  have hcut : OmegaCertifiedCutEq (omegaCertifiedBackwardRay TreeN.zero v)
      (omegaCertifiedForwardRay x) :=
    (omegaCertifiedRayEnd_eq_iff
      (omegaCertifiedBackwardRay TreeN.zero v)
      (omegaCertifiedForwardRay x)).mp h
  exact omegaBackwardForwardCutEq_impossible v x
    (omegaBackwardForwardCutEq_of_certifiedCutEq v x hcut)

end Rootless
end LocalStar

