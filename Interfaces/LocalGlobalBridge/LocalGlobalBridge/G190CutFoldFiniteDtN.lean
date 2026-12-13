import LocalGlobalBridge.G185CanonicalMaterializedOmegaSolver
import Rootless_Global.G173ExecutableFiniteDtN
import Rootless_Global.G177PairDtNMatrixRows

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaCutFoldBoundaryCurrent
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaFiniteCrossEnergy TreeN.zero
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaFiniteFreeResponse_solve_cutFold_canonical_data anchor vs ha g).1
    (omegaFiniteFreeResponse_solve_cutFold_canonical_data anchor vs ha h).1

theorem omegaCutFoldBoundaryCurrent_eq_original
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaCutFoldBoundaryCurrent anchor vs ha g h =
      omegaIndependentBoundaryCurrentValue anchor vs ha g h := by
  unfold omegaCutFoldBoundaryCurrent omegaIndependentBoundaryCurrentValue
  rw [(omegaFiniteFreeResponse_solve_cutFold_canonical_eq_original anchor vs ha g).1,
    (omegaFiniteFreeResponse_solve_cutFold_canonical_eq_original anchor vs ha h).1]

theorem omegaCutFoldBoundaryCurrent_correct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    OmegaIndependentBoundaryFlux anchor vs g h
      (omegaCutFoldBoundaryCurrent anchor vs ha g h) := by
  rw [omegaCutFoldBoundaryCurrent_eq_original anchor vs ha g h]
  exact omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h

def omegaCutFoldFiniteDtNMatrix
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero) : QStar :=
  omegaCutFoldBoundaryCurrent anchor vs ha
    (omegaTerminalImpulse v) (omegaTerminalImpulse w)

theorem omegaCutFoldFiniteDtNMatrix_eq_original
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero) :
    omegaCutFoldFiniteDtNMatrix anchor vs ha v w =
      omegaFiniteDtNMatrix anchor vs ha v w :=
  omegaCutFoldBoundaryCurrent_eq_original anchor vs ha
    (omegaTerminalImpulse v) (omegaTerminalImpulse w)

theorem omegaCutFoldFiniteDtNMatrix_correct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs) :
    OmegaFiniteDtNMatrixSpec anchor vs
      (omegaCutFoldFiniteDtNMatrix anchor vs ha) := by
  intro v hv w hw
  exact ⟨_, _, rfl, rfl, omegaCutFoldBoundaryCurrent_correct
    anchor vs ha (omegaTerminalImpulse v) (omegaTerminalImpulse w)⟩

theorem omegaCutFoldFiniteDtNMatrix_symmetric
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero) (hv : InL v vs) (hw : InL w vs) :
    omegaCutFoldFiniteDtNMatrix anchor vs ha v w =
      omegaCutFoldFiniteDtNMatrix anchor vs ha w v := by
  rw [omegaCutFoldFiniteDtNMatrix_eq_original anchor vs ha v w,
    omegaCutFoldFiniteDtNMatrix_eq_original anchor vs ha w v]
  exact omegaFiniteDtNMatrix_symmetric anchor vs ha v w hv hw

theorem omegaCutFoldFiniteDtNMatrix_positive
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero)
    (hv : InL v vs) (hw : InL w vs) (hne : v ≠ w) :
    𝟘 < omegaCutFoldFiniteDtNMatrix anchor vs ha v v := by
  rw [omegaCutFoldFiniteDtNMatrix_eq_original anchor vs ha v v]
  exact omegaFiniteDtNMatrix_positive anchor vs ha v w hv hw hne

theorem omegaCutFoldFiniteDtNMatrix_eq_pairFast
    (u v x y : OmegaNode TreeN.zero) :
    omegaCutFoldFiniteDtNMatrix u [u, v] (Or.inl rfl) x y =
      omegaPairFastDtNEntry u v x y := by
  rw [omegaCutFoldFiniteDtNMatrix_eq_original u [u, v] (Or.inl rfl) x y]
  exact (omegaPairFastDtNEntry_correct u v x y).symm

end Rootless
end LocalStar
