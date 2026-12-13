import Rootless_Global.G147OmegaMarkedHaarEnergy
import Rootless_Global.G142OmegaHistoricalSkewChart

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

/-- Lossless finite Haar coordinates read as a concrete center-retaining
LocalStar chart. The selected list need not exhaust all Ω-neighbors. -/
def omegaHaarHistoricalChart {b : TreeN}
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (label : Child b → TreeN)
    (U : OmegaNode TreeN.zero → QStar) : LV b → QStar
  | LV.center => U v
  | LV.leaf i => U v +
      (omegaMarkedHaarLongitudinal v cs U +
        omegaMarkedHaarDetail v cs U (label i))

/-- The Haar reparameterisation reconstructs the exact original
primitive Ω chart at every label, even without an arbitrary ground. -/
theorem omegaHaarHistoricalChart_eq_markedR {b : TreeN}
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (label : Child b → TreeN)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaHaarHistoricalChart v cs label U =
      omegaMarkedRChart v label U := by
  funext x
  cases x with
  | center => rfl
  | leaf i =>
      change U v + (omegaMarkedHaarLongitudinal v cs U +
        omegaMarkedHaarDetail v cs U (label i)) =
        U (omegaStep TreeN.zero v (label i))
      exact omegaMarkedHaar_reconstruct v cs U (label i)

/-- Historical alternation survives the LOSSLESS Haar coordinate change.
The historical R-operator acts before Schur elimination. -/
theorem omegaHaarHistoricalSkew_agrees {b : TreeN}
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (label : Child b → TreeN) (i j : Child b)
    (U W : OmegaNode TreeN.zero → QStar) :
    skewForm (comm (respR (pairSel i j)) (respR (single i)))
      (omegaHaarHistoricalChart v cs label U)
      (omegaHaarHistoricalChart v cs label W) =
      omegaHistoryChartSkew v label i j U W := by
  simp only [omegaHaarHistoricalChart_eq_markedR]
  rfl

/-- The original primitive-marked R-quadratic form also survives the
Haar reparameterisation exactly. -/
theorem omegaHaarHistoricalR_quadratic {b : TreeN}
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (label : Child b → TreeN) (A : Child b → Bool)
    (U : OmegaNode TreeN.zero → QStar) :
    pair (omegaHaarHistoricalChart v cs label U)
      (act (respR A) (omegaHaarHistoricalChart v cs label U)) =
      sumC b (fun i => ind (A i) *
        omegaEdgeCost TreeN.zero U (v, label i)) := by
  rw [omegaHaarHistoricalChart_eq_markedR]
  exact omegaMarkedR_quadratic_eq_primitive v label A U

/-- Reversing the marked history reverses the pairing in lossless
Haar coordinates; this is not an orientation of the reduced P-response. -/
theorem omegaHaarHistoricalSkew_reverse {b : TreeN}
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (label : Child b → TreeN)
    {i j : Child b} (hij : i ≠ j)
    (U W : OmegaNode TreeN.zero → QStar) :
    skewForm (comm (respR (pairSel j i)) (respR (single j)))
      (omegaHaarHistoricalChart v cs label U)
      (omegaHaarHistoricalChart v cs label W) =
      -skewForm (comm (respR (pairSel i j)) (respR (single i)))
        (omegaHaarHistoricalChart v cs label U)
        (omegaHaarHistoricalChart v cs label W) := by
  simp only [omegaHaarHistoricalChart_eq_markedR]
  exact omegaHistoryChartSkew_reverse v label hij U W

end Rootless
end LocalStar
