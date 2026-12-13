import Rootless_Global.G0sFiniteDirichletScope
import Rootless_Global.G0uPrimitiveResponse
import Rootless_Global.G0yFiniteCutSuperposition

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteDirichletLeast_global_of_finite_support
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F)
    (hU : omegaFiniteDirichletLeast TreeN.zero F
      (fun v => InL v vs) g U)
    (hSupport : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    OmegaFiniteFreeResponse vs g U (omegaEnergyOn TreeN.zero U F) := by
  have hCost : ∀ e, ¬ InL e F → omegaEdgeCost TreeN.zero U e = 𝟘 := by
    intro e he
    unfold omegaEdgeCost
    rw [hSupport e he]
    exact zero_mul _
  have hBound : omegaEnergyBound TreeN.zero U (omegaEnergyOn TreeN.zero U F) := by
    intro G hG
    unfold omegaEnergyOn
    exact omegaSupportedSum_le F G hF hG (omegaEdgeCost TreeN.zero U)
      (fun e => mul_self_nonneg _) hCost
  refine ⟨hU.1, hBound, ?_⟩
  intro V M hTrace hM
  exact TOField.le_trans (hU.2 V hTrace) (hM F hF)

theorem omegaFiniteCutSum_global_of_finite_minimum
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (a : QStar) (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hL : NodupL (mapL Prod.fst L))
    (hU : omegaFiniteDirichletLeast TreeN.zero (mapL Prod.fst L)
      (fun v => InL v vs) g (omegaFiniteCutSum a L)) :
    OmegaFiniteFreeResponse vs g (omegaFiniteCutSum a L)
      (omegaEnergyOn TreeN.zero (omegaFiniteCutSum a L) (mapL Prod.fst L)) := by
  apply omegaFiniteDirichletLeast_global_of_finite_support
    vs g (omegaFiniteCutSum a L) (mapL Prod.fst L) hL hU
  exact omegaFiniteCutSum_noExterior a L

end Rootless
end LocalStar
