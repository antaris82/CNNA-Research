import Rootless_Global.G172ConstructiveFiniteOmegaSolver
import Rootless_Global.G169DtNMatrixNondegeneracy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaIndependentBoundaryCurrentValue
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaFiniteCrossEnergy TreeN.zero
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaFiniteFreeResponse_solve_data anchor vs ha g).1
    (omegaFiniteFreeResponse_solve_data anchor vs ha h).1

theorem omegaIndependentBoundaryCurrentValue_correct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    OmegaIndependentBoundaryFlux anchor vs g h
      (omegaIndependentBoundaryCurrentValue anchor vs ha g h) := by
  let Sg := omegaFiniteFreeResponse_solve_data anchor vs ha g
  let Sh := omegaFiniteFreeResponse_solve_data anchor vs ha h
  change OmegaIndependentBoundaryFlux anchor vs g h
    (omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) Sg.1 Sh.1)
  exact ⟨Sg.1, Sg.2.1, Sh.1, Sg.2.2,
    Sh.2.2.1, rfl⟩

theorem omegaIndependentBoundaryCurrentValue_unique
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g h = B :=
  omegaIndependentBoundaryFlux_unique anchor vs ha g h _ B
    (omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h) hB

def omegaFiniteDtNMatrix
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero) : QStar :=
  omegaIndependentBoundaryCurrentValue anchor vs ha
    (omegaTerminalImpulse v) (omegaTerminalImpulse w)

theorem omegaFiniteDtNMatrix_correct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs) :
    OmegaFiniteDtNMatrixSpec anchor vs
      (omegaFiniteDtNMatrix anchor vs ha) := by
  intro v hv w hw
  exact ⟨_, _, rfl, rfl, omegaIndependentBoundaryCurrentValue_correct
    anchor vs ha (omegaTerminalImpulse v) (omegaTerminalImpulse w)⟩

theorem omegaFiniteDtNMatrix_symmetric
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero) (hv : InL v vs) (hw : InL w vs) :
    omegaFiniteDtNMatrix anchor vs ha v w =
      omegaFiniteDtNMatrix anchor vs ha w v :=
  omegaFiniteDtNMatrixSpec_symmetric anchor vs ha
    (omegaFiniteDtNMatrix anchor vs ha)
    (omegaFiniteDtNMatrix_correct anchor vs ha) v w hv hw

theorem omegaFiniteDtNMatrix_positive
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero)
    (hv : InL v vs) (hw : InL w vs) (hne : v ≠ w) :
    𝟘 < omegaFiniteDtNMatrix anchor vs ha v v :=
  omegaFiniteDtNMatrixSpec_diag_positive anchor vs ha
    (omegaFiniteDtNMatrix anchor vs ha)
    (omegaFiniteDtNMatrix_correct anchor vs ha) v w hv hw hne

end Rootless
end LocalStar
