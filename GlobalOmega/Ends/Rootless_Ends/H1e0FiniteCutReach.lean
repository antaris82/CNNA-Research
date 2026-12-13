import Rootless_Ends.H1dForwardEndQuotient

namespace LocalStar
namespace Rootless

inductive OmegaFiniteCutReach (axis : TreeN)
    (removed : List (OmegaNode axis)) :
    OmegaNode axis → OmegaNode axis → Prop where
  | refl (v : OmegaNode axis) (hv : ¬ ListOps.InL v removed) :
      OmegaFiniteCutReach axis removed v v
  | forward (v : OmegaNode axis) (c : TreeN)
      (hv : ¬ ListOps.InL v removed)
      (hvc : ¬ ListOps.InL (omegaStep axis v c) removed) :
      OmegaFiniteCutReach axis removed v (omegaStep axis v c)
  | reverse {u v : OmegaNode axis} :
      OmegaFiniteCutReach axis removed u v →
      OmegaFiniteCutReach axis removed v u
  | trans {u v w : OmegaNode axis} :
      OmegaFiniteCutReach axis removed u v →
      OmegaFiniteCutReach axis removed v w →
      OmegaFiniteCutReach axis removed u w

theorem omegaFiniteCutReach_avoids (axis : TreeN)
    (removed : List (OmegaNode axis)) {u v : OmegaNode axis}
    (h : OmegaFiniteCutReach axis removed u v) :
    ¬ ListOps.InL u removed ∧ ¬ ListOps.InL v removed := by
  induction h with
  | refl v hv => exact ⟨hv, hv⟩
  | forward v c hv hvc => exact ⟨hv, hvc⟩
  | reverse h ih => exact ⟨ih.2, ih.1⟩
  | trans h₁ h₂ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

theorem omegaFiniteCutReach_to_reach (axis : TreeN)
    (removed : List (OmegaNode axis)) {u v : OmegaNode axis}
    (h : OmegaFiniteCutReach axis removed u v) :
    OmegaReach axis u v := by
  induction h with
  | refl v hv => exact OmegaReach.refl v
  | forward v c hv hvc => exact OmegaReach.forward v c
  | reverse h ih => exact OmegaReach.reverse ih
  | trans h₁ h₂ ih₁ ih₂ => exact OmegaReach.trans ih₁ ih₂

theorem omegaFiniteCutReach_empty_of_reach (axis : TreeN)
    {u v : OmegaNode axis} (h : OmegaReach axis u v) :
    OmegaFiniteCutReach axis [] u v := by
  induction h with
  | refl v =>
      exact OmegaFiniteCutReach.refl v (by intro hn; cases hn)
  | forward v c =>
      exact OmegaFiniteCutReach.forward v c
        (by intro hn; cases hn) (by intro hn; cases hn)
  | reverse h ih => exact OmegaFiniteCutReach.reverse ih
  | trans h₁ h₂ ih₁ ih₂ => exact OmegaFiniteCutReach.trans ih₁ ih₂

theorem omegaFiniteCutReach_empty_iff_reach (axis : TreeN)
    (u v : OmegaNode axis) :
    OmegaFiniteCutReach axis [] u v ↔ OmegaReach axis u v := by
  constructor
  · intro h
    exact omegaFiniteCutReach_to_reach axis [] h
  · intro h
    exact omegaFiniteCutReach_empty_of_reach axis h

theorem omegaFiniteCutReach_weaken (axis : TreeN)
    (smaller larger : List (OmegaNode axis))
    (hsub : ∀ v : OmegaNode axis,
      ListOps.InL v smaller → ListOps.InL v larger)
    {u v : OmegaNode axis}
    (h : OmegaFiniteCutReach axis larger u v) :
    OmegaFiniteCutReach axis smaller u v := by
  induction h with
  | refl w hw =>
      exact OmegaFiniteCutReach.refl w (fun hm => hw (hsub w hm))
  | forward w c hw hwc =>
      exact OmegaFiniteCutReach.forward w c
        (fun hm => hw (hsub w hm))
        (fun hm => hwc (hsub (omegaStep axis w c) hm))
  | reverse h ih => exact OmegaFiniteCutReach.reverse ih
  | trans h₁ h₂ ih₁ ih₂ => exact OmegaFiniteCutReach.trans ih₁ ih₂

end Rootless
end LocalStar

