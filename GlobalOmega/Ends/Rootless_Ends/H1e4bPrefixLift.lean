import Rootless_Ends.H1e4aSameOriginCompleteness

namespace LocalStar
namespace Rootless

def omegaPrependLabel (c : TreeN) (r : RayOmega) : RayOmega :=
  fun n => match n with
    | [] => c
    | _ :: k => r k

theorem omegaPrependLabel_shift (c : TreeN) (r : RayOmega) :
    omegaShiftRay (omegaPrependLabel c r) (TreeN.succ TreeN.zero) = r := by
  funext k
  change omegaPrependLabel c r (TreeN.succ TreeN.zero + k) = r k
  rw [TreeN.succ_add, TreeN.zero_add]
  rfl

theorem omegaPrepend_tailEq (axis : TreeN) (base : OmegaNode axis)
    (c : TreeN) (r : RayOmega) :
    OmegaTailEq
      (⟨base, omegaPrependLabel c r⟩ : OmegaForwardRay axis)
      (⟨omegaStep axis base c, r⟩ : OmegaForwardRay axis) := by
  refine ⟨TreeN.succ TreeN.zero, TreeN.zero, ?_⟩
  intro k
  have hbase :
      omegaRayVertex axis base (omegaPrependLabel c r)
        (TreeN.succ TreeN.zero) = omegaStep axis base c := by
    rw [omegaRayVertex_succ, omegaRayVertex_zero]
    rfl
  have hshift := omegaForwardVertex_shift axis base (omegaPrependLabel c r)
    (TreeN.succ TreeN.zero) k
  rw [hbase, omegaPrependLabel_shift] at hshift
  change omegaRayVertex axis base (omegaPrependLabel c r)
      (TreeN.succ TreeN.zero + k) =
    omegaRayVertex axis (omegaStep axis base c) r (TreeN.zero + k)
  rw [TreeN.zero_add]
  exact hshift.symm

theorem omegaForwardRay_lift_word (axis : TreeN)
    (base : OmegaNode axis) :
    ∀ (w : Word TreeN) (x : OmegaForwardRay axis),
      omegaDescend axis base w = x.origin →
      ∃ r : RayOmega,
        OmegaTailEq (⟨base, r⟩ : OmegaForwardRay axis) x := by
  intro w
  induction w with
  | nil =>
      intro x hx
      cases x with
      | mk origin labels =>
          change base = origin at hx
          cases hx
          exact ⟨labels, omegaTailEq_refl axis
            (⟨base, labels⟩ : OmegaForwardRay axis)⟩
  | cons c w ih =>
      intro x hx
      have hstep : omegaStep axis (omegaDescend axis base w) c = x.origin := hx
      let p : OmegaForwardRay axis :=
        ⟨omegaDescend axis base w, omegaPrependLabel c x.labels⟩
      obtain ⟨r, hr⟩ := ih p rfl
      have hp : OmegaTailEq p x := by
        have he : OmegaTailEq p
            (⟨omegaStep axis (omegaDescend axis base w) c, x.labels⟩ :
              OmegaForwardRay axis) :=
          omegaPrepend_tailEq axis (omegaDescend axis base w) c x.labels
        exact Eq.mp
          (congrArg
            (fun v : OmegaNode axis =>
              OmegaTailEq p (⟨v, x.labels⟩ : OmegaForwardRay axis))
            hstep) he
      exact ⟨r, omegaTailEq_trans axis
        (⟨base, r⟩ : OmegaForwardRay axis) p x hr hp⟩

theorem omegaForwardRay_lift_cone {axis : TreeN}
    (base : OmegaNode axis) (x : OmegaForwardRay axis)
    (hx : OmegaInCone axis base x.origin) :
    ∃ r : RayOmega,
      OmegaTailEq (⟨base, r⟩ : OmegaForwardRay axis) x := by
  obtain ⟨w, hw⟩ := hx
  exact omegaForwardRay_lift_word axis base w x hw

end Rootless
end LocalStar

