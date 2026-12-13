import LocalGlobalBridge.G182CertifiedQStarNormalizers
import Rootless_Global.G173ExecutableFiniteDtN

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Fully terminating G172 recursion with a certified alternative centre
    evaluator. This does not add a second induction or a second minimization
    proof. It uses the existing source-level solver strategy interface. -/
def omegaFiniteFreeResponse_solve_canonical_data
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponseData vs g :=
  omegaFiniteFreeResponse_solve_data_with_centre
    omegaQCanonicalParallelCentre omegaQCanonicalParallelCentre_eq
    anchor vs ha g

/-- The original variational theorem certifies the computed potential
    and the least energy bound of the canonical-centre strategy. -/
theorem omegaFiniteFreeResponse_solve_canonical_correct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse vs g
      (omegaFiniteFreeResponse_solve_canonical_data anchor vs ha g).1
      (omegaFiniteFreeResponse_solve_canonical_data anchor vs ha g).2.1 :=
  omegaFiniteFreeResponse_solve_with_centre_correct
    omegaQCanonicalParallelCentre omegaQCanonicalParallelCentre_eq
    anchor vs ha g

/-- G101, not a stepwise simulation, identifies the canonical and
    historical solver results on any nonempty finite terminal list. -/
theorem omegaFiniteFreeResponse_solve_canonical_eq_original
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    (omegaFiniteFreeResponse_solve_canonical_data anchor vs ha g).1 =
      (omegaFiniteFreeResponse_solve_data anchor vs ha g).1 ∧
    (omegaFiniteFreeResponse_solve_canonical_data anchor vs ha g).2.1 =
      (omegaFiniteFreeResponse_solve_data anchor vs ha g).2.1 :=
  omegaFiniteFreeResponse_unique_independent anchor vs ha g _ _ _ _
    (omegaFiniteFreeResponse_solve_canonical_correct anchor vs ha g)
    (omegaFiniteFreeResponse_solve_data_correct anchor vs ha g)

/-- Cross-energy, using the *computed* canonical-strategy potentials. -/
def omegaCanonicalBoundaryCurrent
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaFiniteCrossEnergy TreeN.zero
    (omegaComputedTerminalHullEdges anchor vs)
    (omegaFiniteFreeResponse_solve_canonical_data anchor vs ha g).1
    (omegaFiniteFreeResponse_solve_canonical_data anchor vs ha h).1

theorem omegaCanonicalBoundaryCurrent_eq_original
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaCanonicalBoundaryCurrent anchor vs ha g h =
      omegaIndependentBoundaryCurrentValue anchor vs ha g h := by
  unfold omegaCanonicalBoundaryCurrent omegaIndependentBoundaryCurrentValue
  rw [(omegaFiniteFreeResponse_solve_canonical_eq_original anchor vs ha g).1,
    (omegaFiniteFreeResponse_solve_canonical_eq_original anchor vs ha h).1]

/-- A numerical experiment can now compare the actual matrix entries
    from the canonical-centre solver with those of G173. -/
def omegaCanonicalFiniteDtNMatrix
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero) : QStar :=
  omegaCanonicalBoundaryCurrent anchor vs ha
    (omegaTerminalImpulse v) (omegaTerminalImpulse w)

theorem omegaCanonicalFiniteDtNMatrix_eq_original
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (v w : OmegaNode TreeN.zero) :
    omegaCanonicalFiniteDtNMatrix anchor vs ha v w =
      omegaFiniteDtNMatrix anchor vs ha v w :=
  omegaCanonicalBoundaryCurrent_eq_original anchor vs ha
    (omegaTerminalImpulse v) (omegaTerminalImpulse w)

end Rootless
end LocalStar
