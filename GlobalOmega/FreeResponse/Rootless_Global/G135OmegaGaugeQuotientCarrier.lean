import Rootless_Global.G130TraceGaugeEquivalence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The relative rational Ω-terminal carrier, as a primitive quotient of
full potential functions by their common additive terminal constants.
No distinguished terminal is grounded. -/
def OmegaRelativeBoundary (vs : List (OmegaNode TreeN.zero)) : Type :=
  Quot (OmegaTraceGaugeEq vs)

/-- Map an actual global potential to its terminal gauge class. -/
def omegaRelativeBoundaryClass
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) : OmegaRelativeBoundary vs :=
  Quot.mk (OmegaTraceGaugeEq vs) g

/-- A common terminal potential shift is invisible in the quotient. -/
theorem omegaRelativeBoundary_gauge_sound
    (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar)
    (hgh : OmegaTraceGaugeEq vs g h) :
    omegaRelativeBoundaryClass vs g = omegaRelativeBoundaryClass vs h :=
  Quot.sound hgh

/-- The primitive boundary flux is independent of both chosen representatives
of the relative potential and relative test class, as proved in R58. -/
theorem omegaRelativeBoundary_flux_representative_invariant
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g g' h h' : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hg : OmegaTraceGaugeEq vs g g')
    (hh : OmegaTraceGaugeEq vs h h')
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs g' h' B :=
  omegaIndependentFlux_biGauge_trace anchor vs ha g g' h h' B hg hh hB

/-- The quotient class is not specified by a chosen absolute voltage: the
flux is a well-defined *relation* on quotient representatives. -/
theorem omegaRelativeBoundary_flux_value_unique
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g g' h h' : OmegaNode TreeN.zero → QStar) (B D : QStar)
    (hg : OmegaTraceGaugeEq vs g g')
    (hh : OmegaTraceGaugeEq vs h h')
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B)
    (hD : OmegaIndependentBoundaryFlux anchor vs g' h' D) : B = D := by
  have hRepresentatives := omegaRelativeBoundary_flux_representative_invariant
    anchor vs ha g g' h h' B hg hh hB
  exact omegaIndependentBoundaryFlux_unique anchor vs ha g' h' B D
    hRepresentatives hD

end Rootless
end LocalStar
