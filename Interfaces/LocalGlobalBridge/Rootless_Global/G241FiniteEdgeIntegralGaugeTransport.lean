import Rootless_Global.G232FiniteEdgeIntegral
import Rootless_Global.G26PrimitiveGradientUniqueness
import Rootless_Global.G0eGaugeResponseDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteEdgeIntegral_change_anchor
    (a b : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    omegaFiniteEdgeIntegral a F c =
      omegaAddConstant TreeN.zero (omegaFiniteEdgeIntegral b F c)
        (omegaFiniteEdgeIntegral a F c b) := by
  apply omegaPotential_eq_of_anchor_and_drops _ _ b
  · change omegaFiniteEdgeIntegral a F c b =
        omegaFiniteEdgeIntegral b F c b + omegaFiniteEdgeIntegral a F c b
    rw [omegaFiniteEdgeIntegral_anchor, zero_add]
  · intro e
    rw [omegaEdgeDrop_addConstant]
    cases hb : memB e F with
    | true =>
        have he : InL e F := (memB_iff e F).mp hb
        rw [omegaFiniteEdgeIntegral_drop_inside a F hF c e he,
          omegaFiniteEdgeIntegral_drop_inside b F hF c e he]
    | false =>
        have he : ¬ InL e F := (memB_false_iff e F).mp hb
        rw [omegaFiniteEdgeIntegral_drop_outside a F c e he,
          omegaFiniteEdgeIntegral_drop_outside b F c e he]

theorem omegaFiniteEdgeIntegral_change_anchor_point
    (a b x : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    omegaFiniteEdgeIntegral a F c x =
      omegaFiniteEdgeIntegral b F c x + omegaFiniteEdgeIntegral a F c b := by
  have h := congrArg (fun U : OmegaNode TreeN.zero → QStar => U x)
    (omegaFiniteEdgeIntegral_change_anchor a b F hF c)
  exact h

theorem omegaFiniteEdgeIntegral_energy_anchor_independent
    (a b : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero (omegaFiniteEdgeIntegral a F c) F =
      omegaEnergyOn TreeN.zero (omegaFiniteEdgeIntegral b F c) F := by
  rw [omegaFiniteEdgeIntegral_energy a F hF c,
    omegaFiniteEdgeIntegral_energy b F hF c]

end Rootless
end LocalStar
