import Rootless_Global.G106IndependentNestedResponse
import Rootless_Global.G0j21IntrinsicTerminalElimination

open ListOps

namespace LocalStar
namespace Rootless

/-- Equivalence, not merely forward preservation: freely refining a
    nonempty terminal domain preserves the intrinsic bilinear cross-energy
    of two independent primitive global minimisers.  The cross-energy
    implementation in G0j18 is still the existing chart-backed bridge. -/
theorem omegaNestedCrossEnergy_iff
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (E F B : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs h V F) :
    OmegaFiniteFreeCrossEnergy vs g h B ↔
      OmegaFiniteFreeCrossEnergy ws U V B := by
  constructor
  · intro hB
    exact omegaFiniteFreeCrossEnergy_nested_trace
      vs ws hne hsubset g h U V E F B hU hV hB
  · intro hB
    obtain ⟨B', hOld⟩ :=
      omegaFiniteFreeCrossEnergy_exists vs hne g h
    have hNew := omegaFiniteFreeCrossEnergy_nested_trace
      vs ws hne hsubset g h U V E F B' hU hV hOld
    have hEq : B = B' :=
      omegaFiniteFreeCrossEnergy_unique ws U V B B' hB hNew
    rw [hEq]
    exact hOld

/-- A concrete formulation of the dual response's terminal-refinement
    consistency on cross-energy values, without choosing DtN matrix rows. -/
theorem omegaNestedDualValue_coherent
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (E F A B : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs h V F)
    (hOld : OmegaFiniteFreeCrossEnergy vs g h A)
    (hNew : OmegaFiniteFreeCrossEnergy ws U V B) : A = B := by
  have hTransfer := (omegaNestedCrossEnergy_iff
    vs ws hne hsubset g h U V E F A hU hV).mp hOld
  exact omegaFiniteFreeCrossEnergy_unique ws U V A B hTransfer hNew

end Rootless
end LocalStar
