import Rootless_Global.G418SectorPrimitiveEnergyInclusion
import Rootless_Global.G419ResponseVariationalElimination

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSectorCut_exact_energy_order (axis : TreeN) (root : OmegaNode axis)
    (q r : TreeN) (ι : Child q → Child r) (hι : ∀ c, (ι c).idx = c.idx)
    (U : OmegaNode axis → QStar) (A B : QStar)
    (hA : ∀ M, (∀ n, omegaEnergyOn axis U (omegaSectorEdgeCut axis root q n) ≤ M) → A ≤ M)
    (hB : ∀ n, omegaEnergyOn axis U (omegaSectorEdgeCut axis root r n) ≤ B) : A ≤ B := by
  apply hA
  intro n
  exact le_trans (omegaSectorEnergy_embedding axis root q r n ι hι U) (hB n)

theorem omegaFiniteFreeResponse_refinement_strict_of_witness
    (vs ws : List (OmegaNode TreeN.zero)) (hne : ∃ v, InL v vs)
    (hsub : ∀ v, InL v vs → InL v ws)
    (g k U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hgk : ∀ v, InL v vs → g v = k v)
    (hU : OmegaFiniteFreeResponse vs g U E) (hV : OmegaFiniteFreeResponse ws k V M)
    (v : OmegaNode TreeN.zero) (hv : InL v ws) (hneq : U v ≠ k v) : E < M := by
  apply TOField.lt_of_le_of_ne (omegaFiniteFreeResponse_refinement_gap vs ws hsub g k U V E M hgk hU hV)
  intro he
  exact hneq ((omegaFiniteFreeResponse_refinement_eq_iff vs ws hne hsub g k U V E M hgk hU hV).mp he v hv)

theorem omegaComputedDtN_refinement_strict_of_witness (a : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (hsub : ∀ v, InL v vs → InL v ws)
    (g k : OmegaNode TreeN.zero → QStar) (hgk : ∀ v, InL v vs → g v = k v)
    (v : OmegaNode TreeN.zero) (hv : InL v ws) (hneq : (omegaFiniteFreeResponse_solve_data a vs ha g).1 v ≠ k v) :
    omegaIndependentBoundaryCurrentValue a vs ha g g < omegaIndependentBoundaryCurrentValue a ws (hsub a ha) k k := by
  apply TOField.lt_of_le_of_ne ((omegaComputedDtN_elimination_attained a vs ws ha hsub g).2 k hgk)
  intro he
  exact hneq ((omegaComputedDtN_refinement_eq_iff a vs ws ha hsub g k hgk).mp he v hv)

end Rootless
end LocalStar
