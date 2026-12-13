import Rootless_Global.G120BoundaryGaugeDescent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaIndependentFlux_allTests_zero_iff_constant
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    (∀ h, OmegaIndependentBoundaryFlux anchor vs g h 𝟘) ↔
      (∀ v, InL v vs → g v = g anchor) := by
  constructor
  · intro h
    exact omegaIndependentFlux_zero_diagonal_constant_trace
      anchor vs ha g (h g)
  · intro hconst h
    exact omegaIndependentFlux_constant_source_zero
      anchor vs ha g h (g anchor) hconst

theorem omegaIndependentFlux_nonconstant_separated
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar)
    (hnc : ¬ ∀ v, InL v vs → g v = g anchor) :
    ∃ B, OmegaIndependentBoundaryFlux anchor vs g g B ∧ B ≠ 𝟘 := by
  obtain ⟨B, hB⟩ := omegaIndependentBoundaryFlux_exists anchor vs ha g g
  refine ⟨B, hB, ?_⟩
  intro hZero
  have hB0 : OmegaIndependentBoundaryFlux anchor vs g g 𝟘 := by
    rw [hZero] at hB
    exact hB
  exact hnc (omegaIndependentFlux_zero_diagonal_constant_trace
    anchor vs ha g hB0)

theorem omegaIndependentFlux_nonconstant_not_zero_all
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar)
    (hnc : ¬ ∀ v, InL v vs → g v = g anchor) :
    ¬ ∀ h, OmegaIndependentBoundaryFlux anchor vs g h 𝟘 := by
  intro hall
  exact hnc ((omegaIndependentFlux_allTests_zero_iff_constant
    anchor vs ha g).mp hall)

theorem omegaIndependentFlux_nonconstant_positive
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar)
    (hnc : ¬ ∀ v, InL v vs → g v = g anchor) :
    ∃ B, OmegaIndependentBoundaryFlux anchor vs g g B ∧ 𝟘 < B := by
  obtain ⟨B, hB, hnz⟩ := omegaIndependentFlux_nonconstant_separated
    anchor vs ha g hnc
  refine ⟨B, hB, ?_⟩
  apply TOField.lt_of_le_of_ne
    (omegaIndependentFlux_diagonal_nonneg anchor vs ha g B hB)
  intro he
  exact hnz he.symm

end Rootless
end LocalStar
