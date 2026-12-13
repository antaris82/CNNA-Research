import Rootless_Global.G224PrimitiveCutProjectors
import Rootless_Global.G0eGaugeResponseDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Finite-cut reconstruction is independent of the observation anchor at
    the level of all primitive oriented gradients. -/
theorem omegaCutTwoAnchors_equal_drops
    (a b : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation a F U) e =
      omegaEdgeDrop TreeN.zero (omegaFiniteCutTruncation b F U) e := by
  cases h : memB e F with
  | true =>
    have he : InL e F := (memB_iff e F).mp h
    rw [omegaFiniteCutTruncation_drop_inside a F hF U e he,
      omegaFiniteCutTruncation_drop_inside b F hF U e he]
  | false =>
    have he : ¬ InL e F := (memB_false_iff e F).mp h
    rw [omegaFiniteCutTruncation_drop_outside a F U e he,
      omegaFiniteCutTruncation_drop_outside b F U e he]

/-- Re-anchoring changes only the constant gauge of a cut-reconstructed
    potential, regardless of which finite Ω-edges are observed. -/
theorem omegaCutTwoAnchors_change_gauge
    (a b : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCutTruncation a F U =
      omegaAddConstant TreeN.zero (omegaFiniteCutTruncation b F U)
        (omegaFiniteCutTruncation a F U b + -U b) := by
  apply omegaPotential_eq_of_anchor_and_drops _ _ b
  · change omegaFiniteCutTruncation a F U b =
        omegaFiniteCutTruncation b F U b +
          (omegaFiniteCutTruncation a F U b + -U b)
    rw [omegaFiniteCutTruncation_anchor,
      add_comm (omegaFiniteCutTruncation a F U b) (-U b), ← add_assoc,
      add_neg_cancel, zero_add]
  · intro e
    rw [omegaEdgeDrop_addConstant]
    exact omegaCutTwoAnchors_equal_drops a b F hF U e

/-- Any finite energy observation of a cut reconstruction is gauge
    independent, including energy on edges outside the cut support. -/
theorem omegaCutTwoAnchors_energy_invariant
    (a b : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation a F U) H =
      omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation b F U) H := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e _
  unfold omegaEdgeCost
  rw [omegaCutTwoAnchors_equal_drops a b F hF U e]

end Rootless
end LocalStar
