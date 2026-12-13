import Rootless_Global.G223ExplicitCofinalSchedule
import Rootless_Global.G221CofinalFirstHitInterface

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- A fixed primitive edge is eventually visible in the free response for
    the actual explicit terminal enumeration. No modulus is assumed. -/
theorem omegaExplicitCofinalResponse_eventually_dominates_edge
    (anchor : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar)
    (v : OmegaNode TreeN.zero) (c : TreeN) :
    ∃ N, ∀ n, TreeN.PathLE N n →
      omegaEdgeCost TreeN.zero g (v,c) ≤
        (omegaSolvedTerminalChain anchor (omegaCofinalSchedule anchor)
          (omegaCofinalSchedule_anchor anchor)
          (fun i j h => omegaCofinalSchedule_nested anchor j i h) g).energy n := by
  exact omegaCofinalResponse_eventually_dominates_edge
    anchor (omegaCofinalSchedule anchor)
    (omegaCofinalSchedule_anchor anchor)
    (fun i j h => omegaCofinalSchedule_nested anchor j i h)
    (omegaCofinalSchedule_cofinal anchor) g v c

/-- This is a CONSTRUCTIVE conditional refutation of the universal modulus
    assertion. It does not assume not-LPO or assert its metatheoretic status. -/
theorem omegaExplicitCofinalModuli_refuted_of_not_LPO
    (anchor : OmegaNode TreeN.zero)
    (hLPO : ¬ TreeR.LPO) :
    ¬ (∀ g, omegaBoundedEnergy TreeN.zero g →
      ∃ μ, TOField.IsModulus
        (omegaSolvedTerminalChain anchor (omegaCofinalSchedule anchor)
          (omegaCofinalSchedule_anchor anchor)
          (fun i j h => omegaCofinalSchedule_nested anchor j i h) g).energy μ) := by
  intro hmod
  exact hLPO (omegaExplicitCofinalModuli_imply_LPO anchor hmod)

end Rootless
end LocalStar
