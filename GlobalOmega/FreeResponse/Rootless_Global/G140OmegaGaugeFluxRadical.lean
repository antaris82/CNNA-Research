import Rootless_Global.G139OmegaQuotientRefinement
import Rootless_Global.G123DualRadicalCharacterization

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The radical of the direct primitive Ω-boundary current is exactly the
zero gauge class. This is stronger than merely proving the form is PSD,
and it does not select an absolute reference voltage. -/
theorem omegaRelativeBoundary_radical_iff_zeroGauge
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    (∀ h, OmegaIndependentBoundaryFlux anchor vs g h 𝟘) ↔
      OmegaTraceGaugeEq vs g (fun _ => 𝟘) := by
  constructor
  · intro hall
    have hConst := (omegaIndependentFlux_allTests_zero_iff_constant
      anchor vs ha g).mp hall
    refine ⟨g anchor, ?_⟩
    intro v hv
    change g v = 𝟘 + g anchor
    rw [zero_add]
    exact hConst v hv
  · intro hGauge
    obtain ⟨a, hConst⟩ := hGauge
    apply (omegaIndependentFlux_allTests_zero_iff_constant
      anchor vs ha g).mpr
    intro v hv
    have hVal : g v = a := by
      have h := hConst v hv
      rw [zero_add] at h
      exact h
    have hAnchor : g anchor = a := by
      have h := hConst anchor ha
      rw [zero_add] at h
      exact h
    exact hVal.trans hAnchor.symm

/-- Strict response positivity is independent of a gauge representative:
nontriviality is interpreted as nonconstant terminal trace. -/
theorem omegaRelativeBoundary_positive_if_nontrivial
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar)
    (hnc : ¬ OmegaTraceGaugeEq vs g (fun _ => 𝟘)) :
    ∃ B, OmegaIndependentBoundaryFlux anchor vs g g B ∧ 𝟘 < B := by
  apply omegaIndependentFlux_nonconstant_positive anchor vs ha g
  intro hc
  apply hnc
  refine ⟨g anchor, ?_⟩
  intro v hv
  change g v = 𝟘 + g anchor
  rw [zero_add]
  exact hc v hv

end Rootless
end LocalStar
