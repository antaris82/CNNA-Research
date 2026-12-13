import Rootless_Global.G106IndependentNestedResponse
import Rootless_Global.G0j24ExteriorEnergyVisibility

open ListOps

namespace LocalStar
namespace Rootless

/-- Independent primitive existence (G100) combined with the earlier chart-
    based finite-gradient certificate (G0j24).  The latter remains a bridge
    dependency; this theorem is NOT a chart-free gradient-support proof. -/
theorem omegaIndependentResponse_finiteGradient_exists
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U E, OmegaFiniteFreeResponse vs g U E ∧
      omegaFiniteGradient TreeN.zero U := by
  obtain ⟨U, E, hU⟩ :=
    omegaFiniteFreeResponse_exists_independent anchor vs ha g
  refine ⟨U, E, hU, ?_⟩
  exact omegaFiniteFreeResponse_global_finiteGradient
    vs ⟨anchor, ha⟩ g U E hU

/-- The same finite-support representatives belong to the globally bounded
    rational energy class, without changing any primitive edge weight. -/
theorem omegaIndependentResponse_finiteGradient_bounded_exists
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U E, OmegaFiniteFreeResponse vs g U E ∧
      omegaFiniteGradient TreeN.zero U ∧
      omegaBoundedEnergy TreeN.zero U := by
  obtain ⟨U, E, hU, hF⟩ :=
    omegaIndependentResponse_finiteGradient_exists anchor vs ha g
  exact ⟨U, E, hU, hF,
    omegaFiniteGradient_boundedEnergy TreeN.zero U hF⟩

/-- Each independent global finite-terminal minimiser has only finitely
    many outgoing child labels with nonzero flux at each fixed vertex.
    The finite-support proof currently uses the chart-backed G0j24 result. -/
theorem omegaIndependentResponse_finiteLocalFlux_exists
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar)
    (v : OmegaNode TreeN.zero) :
    ∃ U E, OmegaFiniteFreeResponse vs g U E ∧
      omegaFiniteOutFlux TreeN.zero v U := by
  obtain ⟨U, E, hU, hGrad⟩ :=
    omegaIndependentResponse_finiteGradient_exists anchor vs ha g
  exact ⟨U, E, hU,
    omegaFiniteGradient_local_flux TreeN.zero U hGrad v⟩

end Rootless
end LocalStar
