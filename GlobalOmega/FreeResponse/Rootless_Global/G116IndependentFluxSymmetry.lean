import Rootless_Global.G114IndependentFluxBilinearity
import Rootless_Global.G76AffineResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Symmetry is derived from the primitive finite edge sum, not from
    chart-backed Green or DtN symmetry. -/
theorem omegaIndependentFlux_symmetric
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs h g B := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  obtain ⟨V, D, hV⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha h
  have hValue := omegaIndependentBoundaryFlux_value
    anchor vs ha g h U V E B hU hV.1 hB
  refine ⟨V, D, U, hV, hU.1, ?_⟩
  exact hValue.trans
    (omegaFiniteCrossEnergy_comm TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U V)

/-- The primitive functional is affine-linear in the SOURCE trace as well.
    Crucially, the required affine minimizer comes from the independent Ω
    variational theorem G76; it is not supplied as an assumed DtN matrix. -/
theorem omegaIndependentFlux_linear_source
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h k : OmegaNode TreeN.zero → QStar)
    (a B D : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g k B)
    (hD : OmegaIndependentBoundaryFlux anchor vs h k D) :
    OmegaIndependentBoundaryFlux anchor vs
      (fun v => g v + a * h v) k (B + a * D) := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  obtain ⟨V, M, hV⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha h
  have hBU := omegaIndependentBoundaryFlux_value
    anchor vs ha g k U k E B hU (fun _ _ => rfl) hB
  have hDV := omegaIndependentBoundaryFlux_value
    anchor vs ha h k V k M D hV (fun _ _ => rfl) hD
  let C := omegaFiniteCrossEnergy TreeN.zero
    (omegaComputedTerminalHullEdges anchor vs) U V
  let E' : QStar := E + (a + a) * C + (a * a) * M
  have hAffine : OmegaFiniteFreeResponse vs
      (fun v => g v + a * h v) (fun v => U v + a * V v) E' :=
    omegaFiniteFreeResponse_affine_computedHull
      anchor vs g h U V E M a hU hV
  refine ⟨(fun v => U v + a * V v), E', k, hAffine, ?_, ?_⟩
  · intro _ _
    rfl
  · rw [omegaFiniteCrossEnergy_add_scaled_left TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U V k a,
      ← hBU, ← hDV]

/-- Positive-semidefinite diagonal, from the original global energy bound. -/
theorem omegaIndependentFlux_diagonal_nonneg
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g g B) :
    𝟘 ≤ B := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  have hEq := omegaIndependentFlux_self_energy anchor vs ha g U E B hU hB
  rw [hEq]
  exact omegaEnergyBound_nonneg TreeN.zero U E hU.2.1

/-- Kernel of the primitive dual pairing consists of constant terminal
    traces. This is nondegeneracy MODULO constants, without selecting a
    representative or an inverse operator. -/
theorem omegaIndependentFlux_zero_diagonal_constant_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g g 𝟘) :
    ∀ v, InL v vs → g v = g anchor := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  have hZero : (𝟘 : QStar) = E :=
    omegaIndependentFlux_self_energy anchor vs ha g U E 𝟘 hU hB
  have hBound : omegaEnergyBound TreeN.zero U 𝟘 := by
    rw [hZero]
    exact hU.2.1
  intro v hv
  have hSame : U v = U anchor :=
    omegaEnergyBound_zero_reachable TreeN.zero U hBound
      (omega_primitive_connected v anchor)
  exact (hU.1 v hv).symm.trans (hSame.trans (hU.1 anchor ha))

end Rootless
end LocalStar
