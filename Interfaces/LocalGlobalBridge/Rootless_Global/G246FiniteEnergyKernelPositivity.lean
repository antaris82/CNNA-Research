import Rootless_Global.G70FiniteOrthogonality
import Rootless_Global.G0eGaugeResponseDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteCrossEnergy_self_eq_energy
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCrossEnergy TreeN.zero F U U =
      omegaEnergyOn TreeN.zero U F := by
  unfold omegaFiniteCrossEnergy omegaEnergyOn
  apply sumL_congr
  intro e _
  rfl

theorem omegaFiniteCrossEnergy_self_nonneg
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) :
    𝟘 ≤ omegaFiniteCrossEnergy TreeN.zero F U U := by
  rw [omegaFiniteCrossEnergy_self_eq_energy]
  exact omegaEnergyOn_nonneg TreeN.zero U F

theorem omegaFiniteCrossEnergy_self_gauge_invariant
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (c : QStar) :
    omegaFiniteCrossEnergy TreeN.zero F
      (omegaAddConstant TreeN.zero U c)
      (omegaAddConstant TreeN.zero U c) =
    omegaFiniteCrossEnergy TreeN.zero F U U := by
  rw [omegaFiniteCrossEnergy_self_eq_energy,
    omegaFiniteCrossEnergy_self_eq_energy,
    omegaEnergyOn_addConstant]

end Rootless
end LocalStar
