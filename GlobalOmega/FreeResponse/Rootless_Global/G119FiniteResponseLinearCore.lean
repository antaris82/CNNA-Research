import Rootless_Global.G112FiniteGradientFreeResponse
import Rootless_Global.G113IndependentBoundaryFlux

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Finitely supported primitive gradients are closed under arbitrary
    rational affine combinations. The carrier is built from Ω edges,
    not from a separate parallel arithmetic or a chart. -/
theorem omegaFiniteGradient_affine
    (axis : TreeN)
    (U V : OmegaNode axis → QStar) (a : QStar)
    (hU : omegaFiniteGradient axis U)
    (hV : omegaFiniteGradient axis V) :
    omegaFiniteGradient axis (fun x => U x + a * V x) := by
  obtain ⟨F, hF⟩ := hU
  obtain ⟨G, hG⟩ := hV
  refine ⟨appL F G, ?_⟩
  intro e he
  have heF : ¬ InL e F := by
    intro h
    exact he (inL_appL_left G h)
  have heG : ¬ InL e G := by
    intro h
    exact he (inL_appL_right F h)
  rw [omegaEdgeDrop_add_scaled, hF e heF, hG e heG,
    mul_zero, add_zero]

/-- The class of independently constructed primitive Ω free responses
    (with some finite nonempty terminal presentation) is closed under
    rational affine combinations. G112 supplies both directions. -/
theorem omegaPrimitiveFiniteResponse_affineClosure
    (anchor : OmegaNode TreeN.zero)
    (U V : OmegaNode TreeN.zero → QStar) (a : QStar)
    (hU : ∃ vs E, InL anchor vs ∧ OmegaFiniteFreeResponse vs U U E)
    (hV : ∃ ws M, InL anchor ws ∧ OmegaFiniteFreeResponse ws V V M) :
    ∃ zs G, InL anchor zs ∧
      OmegaFiniteFreeResponse zs
        (fun x => U x + a * V x) (fun x => U x + a * V x) G := by
  have hFGU : omegaFiniteGradient TreeN.zero U :=
    (omegaFiniteGradient_iff_primitiveNonemptyResponse anchor U).mpr hU
  have hFGV : omegaFiniteGradient TreeN.zero V :=
    (omegaFiniteGradient_iff_primitiveNonemptyResponse anchor V).mpr hV
  exact (omegaFiniteGradient_iff_primitiveNonemptyResponse
    anchor (fun x => U x + a * V x)).mp
      (omegaFiniteGradient_affine TreeN.zero U V a hFGU hFGV)

end Rootless
end LocalStar
