import Rootless_Global.G159DualProgress
import Rootless_Global.G94FiniteConstructiveWitnesses

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaTerminalImpulse (v x : OmegaNode TreeN.zero) : QStar :=
  if x = v then 𝟙 else 𝟘

def OmegaFiniteDtNMatrixSpec
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (M : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar) : Prop :=
  ∀ v, InL v vs → ∀ w, InL w vs →
    OmegaRelativeBoundaryFlux anchor vs
      (omegaRelativeBoundaryClass vs (omegaTerminalImpulse v))
      (omegaRelativeBoundaryClass vs (omegaTerminalImpulse w)) (M v w)

theorem omegaFiniteDtNMatrixSpec_exists
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs) :
    ∃ M, OmegaFiniteDtNMatrixSpec anchor vs M := by
  have hrow : ∀ v, InL v vs →
      ∃ row : OmegaNode TreeN.zero → QStar,
        ∀ w, InL w vs →
          OmegaRelativeBoundaryFlux anchor vs
            (omegaRelativeBoundaryClass vs (omegaTerminalImpulse v))
            (omegaRelativeBoundaryClass vs (omegaTerminalImpulse w)) (row w) := by
    intro v hv
    obtain ⟨row, _, hrow⟩ := omegaFiniteWitnessFunctions
      vs
      (fun w (B : QStar) (_ : Unit) =>
        OmegaRelativeBoundaryFlux anchor vs
          (omegaRelativeBoundaryClass vs (omegaTerminalImpulse v))
          (omegaRelativeBoundaryClass vs (omegaTerminalImpulse w)) B)
      𝟘 () (by
        intro w hw
        obtain ⟨B, hB⟩ := omegaRelativeBoundaryFlux_exists anchor vs ha
          (omegaRelativeBoundaryClass vs (omegaTerminalImpulse v))
          (omegaRelativeBoundaryClass vs (omegaTerminalImpulse w))
        exact ⟨B, (), hB⟩)
    exact ⟨row, hrow⟩
  obtain ⟨M, _, hM⟩ := omegaFiniteWitnessFunctions
    vs
    (fun v (row : OmegaNode TreeN.zero → QStar) (_ : Unit) =>
      ∀ w, InL w vs →
        OmegaRelativeBoundaryFlux anchor vs
          (omegaRelativeBoundaryClass vs (omegaTerminalImpulse v))
          (omegaRelativeBoundaryClass vs (omegaTerminalImpulse w)) (row w))
    (fun _ => 𝟘) () (by
      intro v hv
      obtain ⟨row, hr⟩ := hrow v hv
      exact ⟨row, (), hr⟩)
  exact ⟨M, hM⟩

theorem omegaFiniteDtNMatrixSpec_unique_on_terminals
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (M N : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hM : OmegaFiniteDtNMatrixSpec anchor vs M)
    (hN : OmegaFiniteDtNMatrixSpec anchor vs N)
    (v w : OmegaNode TreeN.zero) (hv : InL v vs) (hw : InL w vs) :
    M v w = N v w :=
  omegaRelativeBoundaryFlux_unique anchor vs ha _ _ (M v w) (N v w)
    (hM v hv w hw) (hN v hv w hw)

theorem omegaFiniteDtNMatrixSpec_symmetric
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (M : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hM : OmegaFiniteDtNMatrixSpec anchor vs M)
    (v w : OmegaNode TreeN.zero) (hv : InL v vs) (hw : InL w vs) :
    M v w = M w v :=
  omegaRelativeBoundaryFlux_unique anchor vs ha _ _ (M v w) (M w v)
    (hM v hv w hw)
    (omegaRelativeFlux_symmetric anchor vs ha _ _ _ (hM w hw v hv))

theorem omegaFiniteDtNMatrixSpec_diagonal_nonneg
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (M : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hM : OmegaFiniteDtNMatrixSpec anchor vs M)
    (v : OmegaNode TreeN.zero) (hv : InL v vs) :
    𝟘 ≤ M v v := by
  obtain ⟨g, h, hg, hh, hFlux⟩ := hM v hv v hv
  have hGauge : OmegaTraceGaugeEq vs h g :=
    omegaRelativeBoundary_class_exact vs h g (hh.trans hg.symm)
  have hSame := omegaIndependentFlux_testGauge_trace
    anchor vs ha g h g (M v v) hGauge hFlux
  exact omegaIndependentFlux_diagonal_nonneg anchor vs ha g (M v v) hSame

end Rootless
end LocalStar
