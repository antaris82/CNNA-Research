import Rootless_Global.G116IndependentFluxSymmetry
import Rootless_Global.G50ComputedTerminalHull

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Exact finite-current carrier compatibility under nested terminal hulls.
    The old free minimizer has no gradient outside the old hull, therefore
    extending the finite summation domain adds no current pairing. -/
theorem omegaIndependentHullCross_refinement
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ v, InL v vs → InL v ws)
    (g U W : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U W =
    omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor ws) U W := by
  unfold omegaFiniteCrossEnergy
  apply sumL_sub_carrier
    (omegaComputedTerminalHullEdges_nodup anchor vs)
    (omegaComputedTerminalHullEdges_nodup anchor ws)
    (fun e he => omegaComputedTerminalHullEdges_mono anchor vs ws hsub e he)
  intro e _ he
  rw [omegaFreeResponse_computedHull_exterior_zero
    anchor vs g U E hU e he, zero_mul]

/-- The actual primitive boundary current is natural for ANY test data on
    the refined terminals, not only for the harmonic extension of the test
    field. The source data at new terminals are fixed to the old response. -/
theorem omegaIndependentFlux_refines
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (hsub : ∀ v, InL v vs → InL v ws)
    (g h : OmegaNode TreeN.zero → QStar)
    (B : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    ∃ U E, OmegaFiniteFreeResponse vs g U E ∧
      OmegaIndependentBoundaryFlux anchor ws U h B := by
  obtain ⟨U, E, W, hU, hW, hEq⟩ := hB
  have hTrace : ∀ v, InL v vs → W v = h v := hW
  have hValue := omegaIndependentHullCross_extension_invariant
    anchor vs g U E hU W h hTrace
  have hCarrier := omegaIndependentHullCross_refinement
    anchor vs ws hsub g U h E hU
  have hRef := omegaIndependent_refinesTrace vs ws hsub g U E hU
  refine ⟨U, E, hU, U, E, h, hRef, ?_, ?_⟩
  · intro _ _
    rfl
  · exact hEq.trans (hValue.trans hCarrier)

/-- Full relational dual naturality (the unquotiented version of
    Lambda_T i_ST = r_TS^* Lambda_S). Its quantified test function is
    arbitrary, so this is stronger than a free-free cross-energy statement. -/
theorem omegaIndependentFlux_refinement_iff
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (hsub : ∀ v, InL v vs → InL v ws)
    (g h U : OmegaNode TreeN.zero → QStar) (E B : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    OmegaIndependentBoundaryFlux anchor vs g h B ↔
      OmegaIndependentBoundaryFlux anchor ws U h B := by
  have hOldExists := omegaIndependentBoundaryFlux_exists anchor vs ha g h
  obtain ⟨D, hD⟩ := hOldExists
  have hTrans := omegaIndependentFlux_refines
    anchor vs ws hsub g h D hD
  obtain ⟨V, M, hV, hNewD⟩ := hTrans
  have hVeq := (omegaFiniteFreeResponse_unique_independent
    anchor vs ha g V U M E hV hU).1
  rw [hVeq] at hNewD
  constructor
  · intro hB
    obtain ⟨W, N, hW, hNewB⟩ := omegaIndependentFlux_refines
      anchor vs ws hsub g h B hB
    have hWeq := (omegaFiniteFreeResponse_unique_independent
      anchor vs ha g W U N E hW hU).1
    rw [hWeq] at hNewB
    exact hNewB
  · intro hNewB
    have hEqual := omegaIndependentBoundaryFlux_unique
      anchor ws (hsub anchor ha) U h B D hNewB hNewD
    rw [hEqual]
    exact hD

end Rootless
end LocalStar
