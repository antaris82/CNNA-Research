import Rootless_Global.G142OmegaHistoricalSkewChart
import LocalStar.ZornSkewAction

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

/-- **H8, exact conditional four-chart gate.** On a CHOSEN four-label
primitive Ω star chart, reversing two marked selections negates the
historical alternating pairing. The existing LocalStar Zorn results
simultaneously show that the transverse historical block is a derivation,
while its naive full longitudinal block is not. This does not construct a
canonical four-child selection or a global Ω-Zorn product. -/
theorem omegaChosenFourChart_historicalZornGate
    (v : OmegaNode TreeN.zero) (label : Child four → TreeN)
    {i j : Child four} (hij : i ≠ j)
    (U W : OmegaNode TreeN.zero → QStar) :
    (omegaHistoryChartSkew v label j i U W =
      -omegaHistoryChartSkew v label i j U W) ∧
    Zorn.IsDerivation (Zorn.derivZ (Zorn.ttT (histJ i j))) ∧
    ¬ Zorn.IsDerivation (Zorn.blockZ (Zorn.histJ_skew i j)) := by
  exact ⟨omegaHistoryChartSkew_reverse v label hij U W,
    Zorn.hist_ttT_derivation i j,
    Zorn.hist_blockZ_not_derivation hij⟩

end Rootless
end LocalStar
