import Rootless_Global.G173ExecutableFiniteDtN
import Rootless_Global.G168AnchorSectionLinearity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaIndependentBoundaryCurrentValue_gauge
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g g' h h' : OmegaNode TreeN.zero → QStar)
    (hg : OmegaTraceGaugeEq vs g g')
    (hh : OmegaTraceGaugeEq vs h h') :
    omegaIndependentBoundaryCurrentValue anchor vs ha g h =
      omegaIndependentBoundaryCurrentValue anchor vs ha g' h' := by
  have hB := omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h
  have hB' := omegaIndependentFlux_biGauge_trace anchor vs ha
    g g' h h' (omegaIndependentBoundaryCurrentValue anchor vs ha g h)
    hg hh hB
  exact (omegaIndependentBoundaryCurrentValue_unique anchor vs ha g' h'
    (omegaIndependentBoundaryCurrentValue anchor vs ha g h) hB').symm

def omegaRelativeDtNValue
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs) :
    OmegaRelativeBoundary vs → OmegaRelativeBoundary vs → QStar :=
  Quot.lift
    (fun g => Quot.lift
      (fun h => omegaIndependentBoundaryCurrentValue anchor vs ha g h)
      (by
        intro h h' hh
        exact omegaIndependentBoundaryCurrentValue_gauge anchor vs ha
          g g h h' (omegaTraceGaugeEq_refl vs g) hh))
    (by
      intro g g' hg
      funext y
      induction y using Quot.ind with
      | _ h =>
          exact omegaIndependentBoundaryCurrentValue_gauge anchor vs ha
            g g' h h hg (omegaTraceGaugeEq_refl vs h))

theorem omegaRelativeDtNValue_class
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaRelativeDtNValue anchor vs ha
      (omegaRelativeBoundaryClass vs g)
      (omegaRelativeBoundaryClass vs h) =
        omegaIndependentBoundaryCurrentValue anchor vs ha g h := rfl

theorem omegaRelativeDtNValue_correct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs) :
    OmegaRelativeBoundaryFlux anchor vs x y
      (omegaRelativeDtNValue anchor vs ha x y) := by
  induction x using Quot.ind with
  | _ g =>
    induction y using Quot.ind with
    | _ h =>
      change OmegaRelativeBoundaryFlux anchor vs
        (omegaRelativeBoundaryClass vs g)
        (omegaRelativeBoundaryClass vs h)
        (omegaIndependentBoundaryCurrentValue anchor vs ha g h)
      exact ⟨g, h, rfl, rfl,
        omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h⟩

theorem omegaRelativeDtNValue_symmetric
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs) :
    omegaRelativeDtNValue anchor vs ha x y =
      omegaRelativeDtNValue anchor vs ha y x := by
  apply omegaRelativeBoundaryFlux_unique anchor vs ha x y
    (omegaRelativeDtNValue anchor vs ha x y)
    (omegaRelativeDtNValue anchor vs ha y x)
    (omegaRelativeDtNValue_correct anchor vs ha x y)
  exact omegaRelativeFlux_symmetric anchor vs ha y x _
    (omegaRelativeDtNValue_correct anchor vs ha y x)

theorem omegaRelativeDtNValue_linear_test
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y z : OmegaRelativeBoundary vs) (a : QStar) :
    omegaRelativeDtNValue anchor vs ha x
      (omegaRelativeAdd vs y (omegaRelativeScale vs a z)) =
    omegaRelativeDtNValue anchor vs ha x y +
      a * omegaRelativeDtNValue anchor vs ha x z := by
  apply omegaRelativeBoundaryFlux_unique anchor vs ha x
    (omegaRelativeAdd vs y (omegaRelativeScale vs a z))
    (omegaRelativeDtNValue anchor vs ha x
      (omegaRelativeAdd vs y (omegaRelativeScale vs a z)))
    (omegaRelativeDtNValue anchor vs ha x y +
      a * omegaRelativeDtNValue anchor vs ha x z)
    (omegaRelativeDtNValue_correct anchor vs ha _ _)
  exact omegaRelativeFlux_linear_test anchor vs ha x y z a _ _
    (omegaRelativeDtNValue_correct anchor vs ha x y)
    (omegaRelativeDtNValue_correct anchor vs ha x z)

theorem omegaRelativeDtNValue_linear_source
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y z : OmegaRelativeBoundary vs) (a : QStar) :
    omegaRelativeDtNValue anchor vs ha
      (omegaRelativeAdd vs x (omegaRelativeScale vs a y)) z =
    omegaRelativeDtNValue anchor vs ha x z +
      a * omegaRelativeDtNValue anchor vs ha y z := by
  apply omegaRelativeBoundaryFlux_unique anchor vs ha
    (omegaRelativeAdd vs x (omegaRelativeScale vs a y)) z
    (omegaRelativeDtNValue anchor vs ha
      (omegaRelativeAdd vs x (omegaRelativeScale vs a y)) z)
    (omegaRelativeDtNValue anchor vs ha x z +
      a * omegaRelativeDtNValue anchor vs ha y z)
    (omegaRelativeDtNValue_correct anchor vs ha _ _)
  exact omegaRelativeFlux_linear_source anchor vs ha x y z a _ _
    (omegaRelativeDtNValue_correct anchor vs ha x z)
    (omegaRelativeDtNValue_correct anchor vs ha y z)

theorem omegaRelativeDtNValue_diag_zero_iff
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x : OmegaRelativeBoundary vs) :
    omegaRelativeDtNValue anchor vs ha x x = 𝟘 ↔
      x = omegaRelativeZero vs := by
  constructor
  · intro hz
    have h := omegaRelativeDtNValue_correct anchor vs ha x x
    rw [hz] at h
    exact (omegaRelativeFlux_zero_diagonal_iff anchor vs ha x).mp h
  · intro hx
    have hz := (omegaRelativeFlux_zero_diagonal_iff anchor vs ha x).mpr hx
    exact omegaRelativeBoundaryFlux_unique anchor vs ha x x
      (omegaRelativeDtNValue anchor vs ha x x) 𝟘
      (omegaRelativeDtNValue_correct anchor vs ha x x) hz

end Rootless
end LocalStar
