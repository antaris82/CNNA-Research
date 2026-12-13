import Rootless_Ends.H1e7bAdmissibleCutEnds
import Rootless_Ends.H1e4bGlobalCompleteness

namespace LocalStar
namespace Rootless

theorem omegaCertifiedForwardCutEq_of_forwardCutEq {axis : TreeN}
    (x y : OmegaForwardRay axis) (hxy : OmegaForwardCutEq x y) :
    OmegaCertifiedCutEq (omegaCertifiedForwardRay x) (omegaCertifiedForwardRay y) := by
  intro removed
  let boundX : TreeN := omegaFiniteCutBound x removed
  let boundY : TreeN := omegaFiniteCutBound y removed
  refine ⟨boundX + boundY, ?_⟩
  intro k l
  change OmegaFiniteCutReach axis removed
    (omegaForwardVertex x ((boundX + boundY) + k))
    (omegaForwardVertex y ((boundX + boundY) + l))
  have hmiddle : OmegaFiniteCutReach axis removed
      (omegaForwardVertex x (boundX + (boundY + k)))
      (omegaForwardVertex y (boundY + (boundX + l))) :=
    omegaForwardCutEq_tails x y hxy removed (boundY + k) (boundX + l)
  have hleft : (boundX + boundY) + k = boundX + (boundY + k) :=
    TreeN.add_assoc boundX boundY k
  have hright : (boundX + boundY) + l = boundY + (boundX + l) := by
    calc
      (boundX + boundY) + l = boundX + (boundY + l) :=
        TreeN.add_assoc boundX boundY l
      _ = boundY + (boundX + l) :=
        TreeN.add_left_comm boundX boundY l
  exact hleft.symm ▸ hright.symm ▸ hmiddle

theorem omegaForwardCutEq_of_certifiedForwardCutEq {axis : TreeN}
    (x y : OmegaForwardRay axis)
    (hxy : OmegaCertifiedCutEq (omegaCertifiedForwardRay x) (omegaCertifiedForwardRay y)) :
    OmegaForwardCutEq x y := by
  intro removed
  obtain ⟨bound, hbound⟩ := hxy removed
  let boundX : TreeN := omegaFiniteCutBound x removed
  let boundY : TreeN := omegaFiniteCutBound y removed
  have hx : OmegaFiniteCutReach axis removed
      (omegaForwardVertex x boundX)
      (omegaForwardVertex x (boundX + bound)) :=
    omegaForwardRay_tail_connected x removed bound
  have hy : OmegaFiniteCutReach axis removed
      (omegaForwardVertex y boundY)
      (omegaForwardVertex y (boundY + bound)) :=
    omegaForwardRay_tail_connected y removed bound
  have hmiddle : OmegaFiniteCutReach axis removed
      (omegaForwardVertex x (boundX + bound))
      (omegaForwardVertex y (boundY + bound)) := by
    have hr := hbound boundX boundY
    change OmegaFiniteCutReach axis removed
      (omegaForwardVertex x (bound + boundX))
      (omegaForwardVertex y (bound + boundY)) at hr
    rw [TreeN.add_comm bound boundX, TreeN.add_comm bound boundY] at hr
    exact hr
  exact OmegaFiniteCutReach.trans hx
    (OmegaFiniteCutReach.trans hmiddle (OmegaFiniteCutReach.reverse hy))

theorem omegaCertifiedForwardCutEq_iff_forwardCutEq {axis : TreeN}
    (x y : OmegaForwardRay axis) :
    OmegaCertifiedCutEq (omegaCertifiedForwardRay x) (omegaCertifiedForwardRay y) ↔
      OmegaForwardCutEq x y := by
  constructor
  · intro h
    exact omegaForwardCutEq_of_certifiedForwardCutEq x y h
  · intro h
    exact omegaCertifiedForwardCutEq_of_forwardCutEq x y h

theorem omegaCertifiedForwardEnd_eq_iff_forwardCutEq {axis : TreeN}
    (x y : OmegaForwardRay axis) :
    omegaCertifiedRayEndOf (omegaCertifiedForwardRay x) =
      omegaCertifiedRayEndOf (omegaCertifiedForwardRay y) ↔ OmegaForwardCutEq x y := by
  exact (omegaCertifiedRayEnd_eq_iff
    (omegaCertifiedForwardRay x) (omegaCertifiedForwardRay y)).trans
      (omegaCertifiedForwardCutEq_iff_forwardCutEq x y)

theorem omegaCertifiedForwardEnd_eq_iff_forwardEnd
    (x y : OmegaForwardRay TreeN.zero) :
    omegaCertifiedRayEndOf (omegaCertifiedForwardRay x) =
      omegaCertifiedRayEndOf (omegaCertifiedForwardRay y) ↔
        omegaForwardEndOf x = omegaForwardEndOf y := by
  exact (omegaCertifiedForwardEnd_eq_iff_forwardCutEq x y).trans
    (omegaForwardEnd_eq_iff_cutEq x y).symm

def omegaForwardEndIntoCertified :
    OmegaForwardEnd TreeN.zero → OmegaCertifiedRayEnd TreeN.zero :=
  Quotient.lift
    (fun x : OmegaForwardRay TreeN.zero =>
      omegaCertifiedRayEndOf (omegaCertifiedForwardRay x))
    (by
      intro x y h
      exact (omegaCertifiedForwardEnd_eq_iff_forwardCutEq x y).mpr
        (omegaTailEq_implies_forwardCutEq x y h))

theorem omegaForwardEndIntoCertified_mk (x : OmegaForwardRay TreeN.zero) :
    omegaForwardEndIntoCertified (omegaForwardEndOf x) =
      omegaCertifiedRayEndOf (omegaCertifiedForwardRay x) := by
  rfl

theorem omegaForwardEndIntoCertified_injective :
    Function.Injective omegaForwardEndIntoCertified := by
  intro a b
  refine Quotient.inductionOn₂
    (motive := fun u v =>
      omegaForwardEndIntoCertified u = omegaForwardEndIntoCertified v → u = v)
    a b ?_
  intro x y h
  change omegaCertifiedRayEndOf (omegaCertifiedForwardRay x) =
    omegaCertifiedRayEndOf (omegaCertifiedForwardRay y) at h
  change omegaForwardEndOf x = omegaForwardEndOf y
  exact (omegaCertifiedForwardEnd_eq_iff_forwardEnd x y).mp h

end Rootless
end LocalStar

