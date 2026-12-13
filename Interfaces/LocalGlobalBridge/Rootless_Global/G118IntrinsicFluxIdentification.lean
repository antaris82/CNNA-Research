import Rootless_Global.G117IndependentDualNaturality
import Rootless_Global.G0j18IntrinsicCrossEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The direct primitive, chart-free boundary current obeys exactly the
    existing polarization-based cross-energy relation. The proof uses the
    independent Ω affine minimizer, not chart existence. -/
theorem omegaIndependentFlux_implies_intrinsicCross
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hFlux : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaFiniteFreeCrossEnergy vs g h B := by
  obtain ⟨U, E, W, hU, hW, hValue⟩ := hFlux
  obtain ⟨V, D, hV⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha h
  have hEq := omegaIndependentHullCross_extension_invariant
    anchor vs g U E hU W V
    (fun v hv => (hW v hv).trans (hV.1 v hv).symm)
  have hB : B = omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U V :=
    hValue.trans hEq
  have hAffine := omegaFiniteFreeResponse_affine_computedHull
    anchor vs g h U V E D 𝟙 hU hV
  have hData : (fun v => g v + (𝟙 : QStar) * h v) =
      (fun v => g v + h v) := by
    funext v
    rw [one_mul]
  have hSolution : (fun v => U v + (𝟙 : QStar) * V v) =
      (fun v => U v + V v) := by
    funext v
    rw [one_mul]
  rw [hData, hSolution, ← hB, one_mul, one_mul] at hAffine
  exact ⟨E, D, E + (𝟙 + 𝟙) * B + D,
    ⟨U, hU⟩, ⟨V, hV⟩, ⟨fun v => U v + V v, hAffine⟩, rfl⟩

/-- Exact identification, in both directions, of the already existing
    polarization relation with the new chart-independent primitive current.
    No second or incompatible notion of terminal current is introduced. -/
theorem omegaIndependentFlux_iff_intrinsicCross
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar) :
    OmegaIndependentBoundaryFlux anchor vs g h B ↔
      OmegaFiniteFreeCrossEnergy vs g h B := by
  constructor
  · exact omegaIndependentFlux_implies_intrinsicCross anchor vs ha g h B
  · intro hIntrinsic
    obtain ⟨D, hD⟩ := omegaIndependentBoundaryFlux_exists anchor vs ha g h
    have hPolar := omegaIndependentFlux_implies_intrinsicCross
      anchor vs ha g h D hD
    have hEq := omegaFiniteFreeCrossEnergy_unique vs g h B D hIntrinsic hPolar
    rw [hEq]
    exact hD

end Rootless
end LocalStar
