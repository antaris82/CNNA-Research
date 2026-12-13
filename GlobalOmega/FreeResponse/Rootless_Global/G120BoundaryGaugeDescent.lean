import Rootless_Global.G117IndependentDualNaturality
import Rootless_Global.G69SplitGeometry
import Rootless_Global.G0eGaugeResponseDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The direct primitive cross pairing is independent of which already
    specified terminal is used as the hull computation anchor. -/
theorem omegaIndependentHullCross_anchor_invariant
    (anchor other : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (ho : InL other vs)
    (U W : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U W =
    omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges other vs) U W := by
  unfold omegaFiniteCrossEnergy
  apply sumL_perm
    (omegaComputedTerminalHullEdges_nodup anchor vs)
    (omegaComputedTerminalHullEdges_nodup other vs)
    (fun e => omegaComputedHull_terminal_anchor_invariant
      anchor other vs ha ho e)

/-- Anchor choice is a computational device, never an ontic ground. -/
theorem omegaIndependentBoundaryFlux_anchor_invariant
    (anchor other : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (ho : InL other vs)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar) :
    OmegaIndependentBoundaryFlux anchor vs g h B ↔
      OmegaIndependentBoundaryFlux other vs g h B := by
  constructor
  · intro hB
    obtain ⟨U, E, W, hU, hW, hEq⟩ := hB
    refine ⟨U, E, W, hU, hW, ?_⟩
    exact hEq.trans
      (omegaIndependentHullCross_anchor_invariant
        anchor other vs ha ho U W)
  · intro hB
    obtain ⟨U, E, W, hU, hW, hEq⟩ := hB
    refine ⟨U, E, W, hU, hW, ?_⟩
    exact hEq.trans
      (omegaIndependentHullCross_anchor_invariant
        other anchor vs ho ha U W)

/-- A constant test trace is annihilated: the flux descends to boundary
    potentials modulo their common additive constant. -/
theorem omegaIndependentFlux_constant_test_zero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (a : QStar)
    (hConstant : ∀ v, InL v vs → h v = a) :
    OmegaIndependentBoundaryFlux anchor vs g h 𝟘 := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  have hSum : omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U (fun _ => a) = 𝟘 := by
    unfold omegaFiniteCrossEnergy
    apply sumL_eq_zero
    intro e _
    rw [omegaEdgeDrop_const TreeN.zero a e, mul_zero]
  refine ⟨U, E, (fun _ => a), hU, ?_, ?_⟩
  · intro v hv
    exact (hConstant v hv).symm
  · exact hSum.symm

/-- The current is invariant under adding an arbitrary constant to its
    test boundary values. This is the gauge quotient law in relational form. -/
theorem omegaIndependentFlux_test_gauge
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (_ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (a B : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs g
      (omegaAddConstant TreeN.zero h a) B := by
  obtain ⟨U, E, W, hU, hW, hValue⟩ := hB
  refine ⟨U, E, omegaAddConstant TreeN.zero W a, hU, ?_, ?_⟩
  · intro v hv
    change W v + a = h v + a
    rw [hW v hv]
  · have hCross : omegaFiniteCrossEnergy TreeN.zero
        (omegaComputedTerminalHullEdges anchor vs) U
        (omegaAddConstant TreeN.zero W a) =
        omegaFiniteCrossEnergy TreeN.zero
          (omegaComputedTerminalHullEdges anchor vs) U W := by
      unfold omegaFiniteCrossEnergy
      apply sumL_congr
      intro e _
      rw [omegaEdgeDrop_addConstant]
    exact hValue.trans hCross.symm

/-- A constant source trace carries zero primitive current against any
    test trace: constant-shift gauge invariance is two-sided. -/
theorem omegaIndependentFlux_constant_source_zero
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (a : QStar)
    (hConstant : ∀ v, InL v vs → g v = a) :
    OmegaIndependentBoundaryFlux anchor vs g h 𝟘 := by
  exact omegaIndependentFlux_symmetric anchor vs ha h g 𝟘
    (omegaIndependentFlux_constant_test_zero
      anchor vs ha h g a hConstant)

/-- Source gauge invariance is derived from primitive-source linearity
    and the vanishing of constant-source currents, not from a grounded node. -/
theorem omegaIndependentFlux_source_gauge
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (a B : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs
      (omegaAddConstant TreeN.zero g a) h B := by
  have hConst : OmegaIndependentBoundaryFlux anchor vs (fun _ => a) h 𝟘 :=
    omegaIndependentFlux_constant_source_zero anchor vs ha (fun _ => a) h a
      (fun _ _ => rfl)
  have hAdd := omegaIndependentFlux_linear_source anchor vs ha
    g (fun _ => a) h 𝟙 B 𝟘 hB hConst
  have hData : (fun v => g v + (𝟙 : QStar) * (fun _ => a) v) =
      omegaAddConstant TreeN.zero g a := by
    funext v
    change g v + (𝟙 : QStar) * a = g v + a
    rw [one_mul]
  rw [hData, mul_zero, add_zero] at hAdd
  exact hAdd

end Rootless
end LocalStar
