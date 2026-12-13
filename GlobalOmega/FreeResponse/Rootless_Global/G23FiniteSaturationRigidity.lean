import Rootless_Global.G19AnchoredCutReconstruction
import Rootless_Global.G0uPrimitiveResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- A finite set that exhausts a global bound is necessarily the entire
-- nonzero gradient support. The hypothesis is a *proved saturation equality*,
-- not merely an upper bound on a selected finite subgraph.

theorem omegaEnergyBound_saturated_exterior_zero (axis : TreeN)
    (U : OmegaNode axis → QStar) (M : QStar)
    (F : List (OmegaOrientedEdge axis)) (hF : NodupL F)
    (hBound : omegaEnergyBound axis U M)
    (hSat : omegaEnergyOn axis U F = M)
    (e : OmegaOrientedEdge axis) (he : ¬ InL e F) :
    omegaEdgeDrop axis U e = 𝟘 := by
  have hlist : NodupL (e :: F) := ⟨he, hF⟩
  have h := hBound (e :: F) hlist
  change omegaEdgeCost axis U e + omegaEnergyOn axis U F ≤ M at h
  rw [hSat] at h
  have hle : omegaEdgeCost axis U e ≤ 𝟘 := by
    have hh := add_le_add_right (-M) h
    rw [add_assoc, add_neg_cancel, add_zero] at hh
    exact hh
  have hz : omegaEdgeCost axis U e = 𝟘 :=
    TOField.le_antisymm hle (mul_self_nonneg _)
  unfold omegaEdgeCost at hz
  exact eq_zero_of_mul_self_eq_zero hz

theorem omegaEnergyBound_saturated_finiteGradient (axis : TreeN)
    (U : OmegaNode axis → QStar) (M : QStar)
    (F : List (OmegaOrientedEdge axis)) (hF : NodupL F)
    (hBound : omegaEnergyBound axis U M)
    (hSat : omegaEnergyOn axis U F = M) :
    omegaFiniteGradient axis U := by
  refine ⟨F, ?_⟩
  intro e he
  exact omegaEnergyBound_saturated_exterior_zero axis U M F hF hBound hSat e he

theorem omegaFreeResponse_saturated_from_finite_lower_bound
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hLower : ∀ V : OmegaNode TreeN.zero → QStar,
      (∀ v, InL v vs → V v = g v) → E ≤ omegaEnergyOn TreeN.zero V F) :
    omegaEnergyOn TreeN.zero U F = E := by
  exact TOField.le_antisymm (hU.2.1 F hF) (hLower U hU.1)

theorem omegaFreeResponse_finiteLowerBound_exterior_zero
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hLower : ∀ V : OmegaNode TreeN.zero → QStar,
      (∀ v, InL v vs → V v = g v) → E ≤ omegaEnergyOn TreeN.zero V F)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  exact omegaEnergyBound_saturated_exterior_zero TreeN.zero U E F hF hU.2.1
    (omegaFreeResponse_saturated_from_finite_lower_bound vs g U E F hF hU hLower) e he

theorem omegaFreeResponse_finiteLowerBound_cutReconstruction
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hLower : ∀ V : OmegaNode TreeN.zero → QStar,
      (∀ v, InL v vs → V v = g v) → E ≤ omegaEnergyOn TreeN.zero V F)
    (anchor : OmegaNode TreeN.zero) :
    U = omegaFiniteCutSum
      (U anchor + -omegaFiniteCutSum 𝟘 (omegaGradientCutCoordinates U F) anchor)
      (omegaGradientCutCoordinates U F) := by
  apply omegaGradientCutCoordinates_reconstruct_at U F hF ?_ anchor
  intro e he
  exact omegaFreeResponse_finiteLowerBound_exterior_zero
    vs g U E F hF hU hLower e he

end Rootless
end LocalStar
