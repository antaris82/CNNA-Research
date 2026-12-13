import Rootless_Global.G174ConstructiveQuotientDtN

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteCrossEnergy_terminalAnchor_independent
    (a b : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL a vs) (hb : InL b vs)
    (U V : OmegaNode TreeN.zero → QStar) :
    omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges a vs) U V =
    omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges b vs) U V := by
  unfold omegaFiniteCrossEnergy
  apply sumL_perm
    (omegaComputedTerminalHullEdges_nodup a vs)
    (omegaComputedTerminalHullEdges_nodup b vs)
  intro e
  exact (omegaComputedTerminalHullEdges_mem_iff a vs ha e).trans
    (omegaComputedTerminalHullEdges_mem_iff b vs hb e).symm

theorem omegaIndependentBoundaryCurrentValue_anchor_independent
    (a b : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL a vs) (hb : InL b vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue a vs ha g h =
      omegaIndependentBoundaryCurrentValue b vs hb g h := by
  change omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges a vs)
      (omegaFiniteFreeResponse_solve_data a vs ha g).1
      (omegaFiniteFreeResponse_solve_data a vs ha h).1 =
    omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges b vs)
      (omegaFiniteFreeResponse_solve_data b vs hb g).1
      (omegaFiniteFreeResponse_solve_data b vs hb h).1
  rw [((omegaFiniteFreeResponse_solve_anchor_independent
    a b vs ha hb g).1),
    ((omegaFiniteFreeResponse_solve_anchor_independent
    a b vs ha hb h).1)]
  exact omegaFiniteCrossEnergy_terminalAnchor_independent a b vs ha hb _ _

theorem omegaFiniteDtNMatrix_anchor_independent
    (a b : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL a vs) (hb : InL b vs)
    (v w : OmegaNode TreeN.zero) :
    omegaFiniteDtNMatrix a vs ha v w =
      omegaFiniteDtNMatrix b vs hb v w :=
  omegaIndependentBoundaryCurrentValue_anchor_independent a b vs ha hb
    (omegaTerminalImpulse v) (omegaTerminalImpulse w)

theorem omegaRelativeDtNValue_anchor_independent
    (a b : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL a vs) (hb : InL b vs)
    (x y : OmegaRelativeBoundary vs) :
    omegaRelativeDtNValue a vs ha x y =
      omegaRelativeDtNValue b vs hb x y := by
  induction x using Quot.ind with
  | _ g =>
    induction y using Quot.ind with
    | _ h =>
      change omegaIndependentBoundaryCurrentValue a vs ha g h =
        omegaIndependentBoundaryCurrentValue b vs hb g h
      exact omegaIndependentBoundaryCurrentValue_anchor_independent
        a b vs ha hb g h

theorem omegaRelativeDtNValue_diagonal_nonneg
    (a : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (x : OmegaRelativeBoundary vs) :
    𝟘 ≤ omegaRelativeDtNValue a vs ha x x := by
  obtain ⟨g, h, hg, hh, hFlux⟩ :=
    omegaRelativeDtNValue_correct a vs ha x x
  have hGauge : OmegaTraceGaugeEq vs h g :=
    omegaRelativeBoundary_class_exact vs h g (hh.trans hg.symm)
  have hSame := omegaIndependentFlux_testGauge_trace a vs ha g h g
    (omegaRelativeDtNValue a vs ha x x) hGauge hFlux
  exact omegaIndependentFlux_diagonal_nonneg a vs ha g _ hSame

theorem omegaRelativeDtNValue_diagonal_pos
    (a : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (x : OmegaRelativeBoundary vs) (hx : x ≠ omegaRelativeZero vs) :
    𝟘 < omegaRelativeDtNValue a vs ha x x := by
  apply TOField.lt_of_le_of_ne
    (omegaRelativeDtNValue_diagonal_nonneg a vs ha x)
  intro he
  exact hx ((omegaRelativeDtNValue_diag_zero_iff a vs ha x).mp he.symm)

theorem omegaRelativeDtNValue_separates
    (a : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL a vs)
    (x y : OmegaRelativeBoundary vs)
    (heq : ∀ z, omegaRelativeDtNValue a vs ha x z =
      omegaRelativeDtNValue a vs ha y z) : x = y := by
  apply omegaRelativeFlux_separates_classes a vs ha x y
  intro z B hB
  have hxB := omegaRelativeBoundaryFlux_unique a vs ha x z
    (omegaRelativeDtNValue a vs ha x z) B
    (omegaRelativeDtNValue_correct a vs ha x z) hB
  have hyB : omegaRelativeDtNValue a vs ha y z = B :=
    (heq z).symm.trans hxB
  rw [← hyB]
  exact omegaRelativeDtNValue_correct a vs ha y z

end Rootless
end LocalStar
