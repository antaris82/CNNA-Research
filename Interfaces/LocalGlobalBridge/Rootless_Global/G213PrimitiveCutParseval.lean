import Rootless_Global.G208PrimitiveCutTailDensity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCutTruncation_drop_piecewise
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation anchor F U) e =
      if memB e F then omegaEdgeDrop TreeN.zero U e else 𝟘 := by
  cases he : memB e F with
  | true =>
      rw [omegaFiniteCutTruncation_drop_inside anchor F hF U e
        ((memB_iff e F).mp he)]
      rfl
  | false =>
      rw [omegaFiniteCutTruncation_drop_outside anchor F U e
        ((memB_false_iff e F).mp he)]
      rfl

theorem omegaCutTruncation_energy_parseval
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero U H =
      omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor F U) H +
      omegaEnergyOn TreeN.zero
        (fun v => U v + -omegaFiniteCutTruncation anchor F U v) H := by
  unfold omegaEnergyOn
  rw [← sumL_add]
  apply sumL_congr
  intro e _
  unfold omegaEdgeCost
  cases he : memB e F with
  | true =>
      have hc := omegaFiniteCutTruncation_drop_inside anchor F hF U e
        ((memB_iff e F).mp he)
      simp only [omegaEdgeDrop_sub_potentials, hc,
        add_neg_cancel, zero_mul, add_zero]
  | false =>
      have hc := omegaFiniteCutTruncation_drop_outside anchor F U e
        ((memB_false_iff e F).mp he)
      simp only [omegaEdgeDrop_sub_potentials, hc,
        neg_zero, add_zero, zero_mul, zero_add]

theorem omegaCutTruncation_error_exact
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero
      (fun v => U v + -omegaFiniteCutTruncation anchor F U v) H =
      sumL H (omegaPrimitiveExteriorCost U F) :=
  omegaCutError_energy_eq_exterior anchor F hF U H

theorem omegaCutTruncation_error_on_carrier_zero
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero
      (fun v => U v + -omegaFiniteCutTruncation anchor F U v) F = 𝟘 := by
  rw [omegaCutTruncation_error_exact anchor F hF U F]
  apply sumL_eq_zero
  intro e he
  unfold omegaPrimitiveExteriorCost
  rw [memB_true he]
  rfl

end Rootless
end LocalStar
