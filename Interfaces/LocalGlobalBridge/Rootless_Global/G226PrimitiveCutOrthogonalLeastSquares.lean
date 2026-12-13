import Rootless_Global.G224PrimitiveCutProjectors
import Rootless_Global.G70FiniteOrthogonality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The truncation error is orthogonal to EVERY gradient supported in the
    selected primitive edge carrier, independently of the observation list. -/
theorem omegaCutError_orthogonal_supported
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U V : OmegaNode TreeN.zero → QStar)
    (hV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaFiniteCrossEnergy TreeN.zero H
      (fun x => U x + -omegaFiniteCutTruncation anchor F U x) V = 𝟘 := by
  unfold omegaFiniteCrossEnergy
  apply sumL_eq_zero
  intro e _
  rw [omegaEdgeDrop_sub_potentials]
  haveI : Decidable (InL e F) :=
    decidable_of_iff _ (memB_iff e F)
  by_cases he : InL e F
  · rw [omegaFiniteCutTruncation_drop_inside anchor F hF U e he,
      add_neg_cancel, zero_mul]
  · rw [hV e he, mul_zero]

/-- Two finite cut projections have orthogonal residual and retained part. -/
theorem omegaCutError_orthogonal_projection
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U V : OmegaNode TreeN.zero → QStar)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaFiniteCrossEnergy TreeN.zero H
      (fun x => U x + -omegaFiniteCutTruncation anchor F U x)
      (omegaFiniteCutTruncation anchor F V) = 𝟘 := by
  apply omegaCutError_orthogonal_supported anchor F hF U
    (omegaFiniteCutTruncation anchor F V)
  · intro e he
    exact omegaFiniteCutTruncation_drop_outside anchor F V e he

/-- The truncated primitive gradient is a least-square approximant on
    EVERY finite test edge list among all potentials supported on F. -/
theorem omegaCutProjection_least_square
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U V : OmegaNode TreeN.zero → QStar)
    (hV : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero V e = 𝟘)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero
      (fun x => U x + -omegaFiniteCutTruncation anchor F U x) H ≤
    omegaEnergyOn TreeN.zero (fun x => U x + -V x) H := by
  unfold omegaEnergyOn
  apply sumL_le
  intro e _
  unfold omegaEdgeCost
  rw [omegaEdgeDrop_sub_potentials, omegaEdgeDrop_sub_potentials]
  haveI : Decidable (InL e F) :=
    decidable_of_iff _ (memB_iff e F)
  by_cases he : InL e F
  · rw [omegaFiniteCutTruncation_drop_inside anchor F hF U e he,
      add_neg_cancel, zero_mul]
    exact mul_self_nonneg _
  · rw [omegaFiniteCutTruncation_drop_outside anchor F U e he,
      hV e he, neg_zero, add_zero]
    exact TOField.le_refl _

/-- Any second finite cut projection is a valid competitor for the first. -/
theorem omegaCutProjection_error_le_competitor
    (anchor : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U V : OmegaNode TreeN.zero → QStar)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero
      (fun x => U x + -omegaFiniteCutTruncation anchor F U x) H ≤
    omegaEnergyOn TreeN.zero
      (fun x => U x + -omegaFiniteCutTruncation anchor F V x) H := by
  apply omegaCutProjection_least_square anchor F hF U
    (omegaFiniteCutTruncation anchor F V)
  · intro e he
    exact omegaFiniteCutTruncation_drop_outside anchor F V e he

end Rootless
end LocalStar
