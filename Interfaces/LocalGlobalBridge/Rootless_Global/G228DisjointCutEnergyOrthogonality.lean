import Rootless_Global.G226PrimitiveCutOrthogonalLeastSquares
import Rootless_Global.G70FiniteOrthogonality

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Disjoint primitive cut carriers have orthogonal projected gradients on
    every finite observation edge list. This is stronger than the mere
    commutativity of two overlapping cut projections. -/
theorem omegaDisjointCutProjections_cross_zero
    (anchor : OmegaNode TreeN.zero)
    (F G : List (OmegaOrientedEdge TreeN.zero))
    (_hF : NodupL F) (_hG : NodupL G)
    (hdisj : ∀ e, InL e F → ¬ InL e G)
    (U V : OmegaNode TreeN.zero → QStar)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaFiniteCrossEnergy TreeN.zero H
      (omegaFiniteCutTruncation anchor F U)
      (omegaFiniteCutTruncation anchor G V) = 𝟘 := by
  unfold omegaFiniteCrossEnergy
  apply sumL_eq_zero
  intro e _
  haveI : Decidable (InL e F) :=
    decidable_of_iff _ (memB_iff e F)
  by_cases he : InL e F
  · have hg : ¬ InL e G := hdisj e he
    rw [omegaFiniteCutTruncation_drop_outside anchor G V e hg, mul_zero]
  · rw [omegaFiniteCutTruncation_drop_outside anchor F U e he, zero_mul]

/-- On disjoint primitive carriers the energy of the sum is the sum of
    energies, without double-counting their supports. -/
theorem omegaDisjointCutProjections_energy_add
    (anchor : OmegaNode TreeN.zero)
    (F G : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (hG : NodupL G)
    (hdisj : ∀ e, InL e F → ¬ InL e G)
    (U V : OmegaNode TreeN.zero → QStar)
    (H : List (OmegaOrientedEdge TreeN.zero)) :
    omegaEnergyOn TreeN.zero
      (fun x => omegaFiniteCutTruncation anchor F U x +
        omegaFiniteCutTruncation anchor G V x) H =
    omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor F U) H +
      omegaEnergyOn TreeN.zero (omegaFiniteCutTruncation anchor G V) H := by
  have h := omegaEnergyOn_add_scaled TreeN.zero H
    (omegaFiniteCutTruncation anchor F U)
    (omegaFiniteCutTruncation anchor G V) (𝟙 : QStar)
  simp only [omegaDisjointCutProjections_cross_zero anchor F G hF hG hdisj U V H,
    mul_zero, add_zero, one_mul] at h
  exact h

end Rootless
end LocalStar
