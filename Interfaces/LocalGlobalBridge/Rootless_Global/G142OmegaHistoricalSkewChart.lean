import Rootless_Global.G141OmegaHistoricalDualSchurGate
import LocalStar.HistoryDuality

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

/-- An oriented historical alternating pairing of two *global Ω potentials*
read on a chosen finite labelled star chart. Its operator is the local
center-retained primitive R-history, not the static reduced P-operator.
The labelling and order are explicit noncanonical inputs. -/
def omegaHistoryChartSkew {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (i j : Child b) (U W : OmegaNode TreeN.zero → QStar) : QStar :=
  skewForm (comm (respR (pairSel i j)) (respR (single i)))
    (omegaMarkedRChart v label U) (omegaMarkedRChart v label W)

/-- The chart historical pairing is alternating in its two Ω-potential
arguments. The conclusion uses only finite primitive-labelled matrices. -/
theorem omegaHistoryChartSkew_antisymm {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (i j : Child b) (U W : OmegaNode TreeN.zero → QStar) :
    omegaHistoryChartSkew v label i j U W =
      -omegaHistoryChartSkew v label i j W U := by
  unfold omegaHistoryChartSkew skewForm
  exact pair_act_skew
    (comm_skew (respR_symm (pairSel i j)) (respR_symm (single i)))
    (omegaMarkedRChart v label W) (omegaMarkedRChart v label U)

/-- Reversing the order of two distinct primitive-labelled selections
reverses the historical alternating form on the same Ω-potential chart. -/
theorem omegaHistoryChartSkew_reverse {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    {i j : Child b} (hij : i ≠ j)
    (U W : OmegaNode TreeN.zero → QStar) :
    omegaHistoryChartSkew v label j i U W =
      -omegaHistoryChartSkew v label i j U W := by
  unfold omegaHistoryChartSkew
  apply skewForm_neg_op
  intro u w
  change comm (respR (pairSel j i)) (respR (single j)) u w =
    -comm (respR (pairSel i j)) (respR (single i)) u w
  exact two_child_last_opposite ([] : Word (Child b))
    (fun e => hij e.symm) u w

end Rootless
end LocalStar
