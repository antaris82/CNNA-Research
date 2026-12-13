import Rootless_Global.G113IndependentBoundaryFlux

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The direct primitive terminal functional is additive and homogeneous in
    its test argument; no inverse DtN map or chart is postulated. -/
theorem omegaIndependentFlux_linear_test
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h k : OmegaNode TreeN.zero → QStar)
    (a B D : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B)
    (hD : OmegaIndependentBoundaryFlux anchor vs g k D) :
    OmegaIndependentBoundaryFlux anchor vs g
      (fun v => h v + a * k v) (B + a * D) := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  have hBh := omegaIndependentBoundaryFlux_value anchor vs ha g h U h E B
    hU (fun _ _ => rfl) hB
  have hDk := omegaIndependentBoundaryFlux_value anchor vs ha g k U k E D
    hU (fun _ _ => rfl) hD
  refine ⟨U, E, (fun v => h v + a * k v), hU, ?_, ?_⟩
  · intro _ _
    rfl
  · rw [omegaFiniteCrossEnergy_add_scaled_right TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U h k a,
      ← hBh, ← hDk]

/-- The independent functional has the original finite free energy as its
    value on the same boundary data. The energy has no factor 1/2. -/
theorem omegaIndependentFlux_self_energy
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g U : OmegaNode TreeN.zero → QStar)
    (E B : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hB : OmegaIndependentBoundaryFlux anchor vs g g B) :
    B = E := by
  have hValue := omegaIndependentBoundaryFlux_value
    anchor vs ha g g U U E B hU hU.1 hB
  have hSat := omegaFreeResponse_computedHull_saturates
    anchor vs g U E hU
  calc
    B = omegaFiniteCrossEnergy TreeN.zero
          (omegaComputedTerminalHullEdges anchor vs) U U := hValue
    _ = omegaEnergyOn TreeN.zero U
          (omegaComputedTerminalHullEdges anchor vs) := rfl
    _ = E := hSat

/-- Congruence of the source boundary trace, without requiring a total
    pointwise equality of global boundary functions. -/
theorem omegaIndependentFlux_source_trace_congr
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g k h : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hgk : ∀ v, InL v vs → g v = k v)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs k h B := by
  obtain ⟨U, E, W, hU, hW, hBeq⟩ := hB
  have hUk : OmegaFiniteFreeResponse vs k U E := by
    refine ⟨?_, hU.2.1, ?_⟩
    · intro v hv
      exact (hU.1 v hv).trans (hgk v hv)
    · intro V M hV hM
      exact hU.2.2 V M (fun v hv => (hV v hv).trans (hgk v hv).symm) hM
  exact ⟨U, E, W, hUk, hW, hBeq⟩

end Rootless
end LocalStar
