import Rootless_Ends.H1e4bPrefixLift

namespace LocalStar
namespace Rootless

theorem omegaForwardCutEq_to_tailEq_of_sharedPast {axis : TreeN}
    (x y : OmegaForwardRay axis) (hxy : OmegaForwardCutEq x y)
    (hshared : ∃ base : OmegaNode axis,
      OmegaInCone axis base x.origin ∧ OmegaInCone axis base y.origin) :
    OmegaTailEq x y := by
  obtain ⟨base, hbx, hby⟩ := hshared
  obtain ⟨rx, hx⟩ := omegaForwardRay_lift_cone base x hbx
  obtain ⟨ry, hy⟩ := omegaForwardRay_lift_cone base y hby
  let X : OmegaForwardRay axis := ⟨base, rx⟩
  let Y : OmegaForwardRay axis := ⟨base, ry⟩
  have hXx : OmegaForwardCutEq X x :=
    omegaTailEq_implies_forwardCutEq X x hx
  have hYy : OmegaForwardCutEq Y y :=
    omegaTailEq_implies_forwardCutEq Y y hy
  have hXY : OmegaForwardCutEq X Y :=
    omegaForwardCutEq_trans axis X x Y hXx
      (omegaForwardCutEq_trans axis x y Y hxy
        (omegaForwardCutEq_symm axis Y y hYy))
  have hTailXY : OmegaTailEq X Y :=
    omegaForwardCutEq_same_origin_tailEq base rx ry hXY
  exact omegaTailEq_trans axis x X y
    (omegaTailEq_symm axis X x hx)
    (omegaTailEq_trans axis X Y y hTailXY hy)

theorem omegaForwardCutEq_implies_tailEq
    (x y : OmegaForwardRay TreeN.zero)
    (hxy : OmegaForwardCutEq x y) : OmegaTailEq x y := by
  have hshared : OmegaSharedPast x.origin y.origin :=
    omega_shared_past x.origin y.origin
  exact omegaForwardCutEq_to_tailEq_of_sharedPast x y hxy hshared

theorem omegaForwardCutEq_iff_tailEq
    (x y : OmegaForwardRay TreeN.zero) :
    OmegaForwardCutEq x y ↔ OmegaTailEq x y := by
  constructor
  · intro h
    exact omegaForwardCutEq_implies_tailEq x y h
  · intro h
    exact omegaTailEq_implies_forwardCutEq x y h

theorem omegaForwardEnd_eq_iff_cutEq
    (x y : OmegaForwardRay TreeN.zero) :
    omegaForwardEndOf x = omegaForwardEndOf y ↔ OmegaForwardCutEq x y := by
  exact (omegaForwardEnd_eq_iff x y).trans
    (omegaForwardCutEq_iff_tailEq x y).symm

end Rootless
end LocalStar

