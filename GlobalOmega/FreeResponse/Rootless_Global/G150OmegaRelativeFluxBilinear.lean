import Rootless_Global.G148OmegaRelativeLinearCarrier
import Rootless_Global.G116IndependentFluxSymmetry

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The primitive Ω boundary-current RELATION is linear in its test
quotient class. Unlike a postulated DtN, the argument uses the actual
G114 variational functional and the G130 gauge invariance. -/
theorem omegaRelativeFlux_linear_test
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y z : OmegaRelativeBoundary vs)
    (a B D : QStar)
    (hB : OmegaRelativeBoundaryFlux anchor vs x y B)
    (hD : OmegaRelativeBoundaryFlux anchor vs x z D) :
    OmegaRelativeBoundaryFlux anchor vs x
      (omegaRelativeAdd vs y (omegaRelativeScale vs a z))
      (B + a * D) := by
  obtain ⟨g, h, hg, hh, hFlux⟩ := hB
  obtain ⟨g', k, hg', hk, hFlux'⟩ := hD
  have hGauge : OmegaTraceGaugeEq vs g' g :=
    omegaRelativeBoundary_class_exact vs g' g (hg'.trans hg.symm)
  have hAligned := omegaIndependentFlux_sourceGauge_trace
    anchor vs ha g' g k D hGauge hFlux'
  have hLinear := omegaIndependentFlux_linear_test
    anchor vs ha g h k a B D hFlux hAligned
  have hTarget :
      omegaRelativeBoundaryClass vs (fun v => h v + a * k v) =
        omegaRelativeAdd vs y (omegaRelativeScale vs a z) := by
    rw [← hh, ← hk]
    rfl
  exact ⟨g, (fun v => h v + a * k v), hg, hTarget, hLinear⟩

/-- The same current relation is linear in the source quotient class.
This uses the affine free-minimizer theorem, not any matrix assumption. -/
theorem omegaRelativeFlux_linear_source
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y z : OmegaRelativeBoundary vs)
    (a B D : QStar)
    (hB : OmegaRelativeBoundaryFlux anchor vs x z B)
    (hD : OmegaRelativeBoundaryFlux anchor vs y z D) :
    OmegaRelativeBoundaryFlux anchor vs
      (omegaRelativeAdd vs x (omegaRelativeScale vs a y)) z
      (B + a * D) := by
  obtain ⟨g, h, hg, hh, hFlux⟩ := hB
  obtain ⟨k, h', hk, hh', hFlux'⟩ := hD
  have hGauge : OmegaTraceGaugeEq vs h' h :=
    omegaRelativeBoundary_class_exact vs h' h (hh'.trans hh.symm)
  have hAligned := omegaIndependentFlux_testGauge_trace
    anchor vs ha k h' h D hGauge hFlux'
  have hLinear := omegaIndependentFlux_linear_source
    anchor vs ha g k h a B D hFlux hAligned
  have hSource :
      omegaRelativeBoundaryClass vs (fun v => g v + a * k v) =
        omegaRelativeAdd vs x (omegaRelativeScale vs a y) := by
    rw [← hg, ← hk]
    rfl
  exact ⟨(fun v => g v + a * k v), h, hSource, hh, hLinear⟩

/-- The quotient-level relation remains symmetric. -/
theorem omegaRelativeFlux_symmetric
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs) (B : QStar)
    (hB : OmegaRelativeBoundaryFlux anchor vs x y B) :
    OmegaRelativeBoundaryFlux anchor vs y x B := by
  obtain ⟨g, h, hg, hh, hFlux⟩ := hB
  exact ⟨h, g, hh, hg,
    omegaIndependentFlux_symmetric anchor vs ha g h B hFlux⟩

end Rootless
end LocalStar
