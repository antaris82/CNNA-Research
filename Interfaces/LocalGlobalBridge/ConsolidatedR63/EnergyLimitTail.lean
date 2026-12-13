-- R63 research candidate: existence of an exhaustion energy limit implies
-- tail-tightness. No reverse implication or completeness principle is assumed.
import ConsolidatedR62.EnergyLimitCross
import Rootless_Global.G745HaarTailStrength
import TreeAnalysis.CompletenessStrength

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

/-- Real convergence of exhaustion energies implies the global tail-tight
    property, without selecting a sequence of representatives or a modulus. -/
theorem r63_energyLimit_implies_tailTight
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (E : TreeR QStar)
    (hE : r62EnergyConverges U E) :
    OmegaRealTailTight U := by
  exact (r27TailTight_iff_exhaustion_cauchy U).mpr
    (TreeR.rcauchy_of_converges hE)

#print axioms LocalStar.Rootless.r63_energyLimit_implies_tailTight
