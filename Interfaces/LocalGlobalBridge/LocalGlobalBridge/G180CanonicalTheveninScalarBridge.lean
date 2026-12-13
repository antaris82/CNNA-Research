import Rootless_Global.G65ExactSeriesEnergy
import LocalStar.RationalNormalOps

open CSR CRing TField TOField TreeQ ListOps

namespace LocalStar
namespace Rootless

/-- Computational alternative for the derived series conductance. The
    input primitive unit conductance remains exactly one. Each of the
    intermediate addition, reciprocal, and multiplication is normalized. -/
def omegaSeriesConductanceCanonical (c : QStar) : Frac :=
  RatNF.canonicalMul c
    ((TreeQ.ofF (RatNF.canonicalInv
      ((TreeQ.ofF (RatNF.canonicalAdd (𝟙 : QStar) c)) : QStar))) : QStar)

/-- The canonical arithmetic returns the already-proved G58 series
    conductance, not a new physical series rule. -/
theorem omegaSeriesConductanceCanonical_correct (c : QStar) :
    (TreeQ.ofF (omegaSeriesConductanceCanonical c) : QStar) =
      omegaSeriesEffectiveConductance c := by
  unfold omegaSeriesConductanceCanonical omegaSeriesEffectiveConductance
  rw [RatNF.canonicalMul_represents,
    RatNF.canonicalInv_represents,
    RatNF.canonicalAdd_represents]
  rfl

/-- The final result of the series step is canonical. -/
theorem omegaSeriesConductanceCanonical_normal (c : QStar) :
    RatNF.nf (omegaSeriesConductanceCanonical c) =
      omegaSeriesConductanceCanonical c := by
  unfold omegaSeriesConductanceCanonical
  exact RatNF.canonicalMul_idempotent c
    ((TreeQ.ofF (RatNF.canonicalInv
      ((TreeQ.ofF (RatNF.canonicalAdd (𝟙 : QStar) c)) : QStar))) : QStar)

/-- A normalized scalar computation for the last inversion and product
    of G57's weighted junction centre. The total and moment are still
    supplied by G55's QStar operations: this is NOT YET a full Frac fold. -/
def omegaParallelCentreCanonicalLastStep
    (L : List OmegaTheveninProfile) : Frac :=
  RatNF.canonicalMul
    ((TreeQ.ofF (RatNF.canonicalInv
      (omegaWeightedTotal L (fun P => P.conductance))) : QStar))
    (omegaWeightedMoment L (fun P => P.conductance) (fun P => P.source))

/-- The last-step canonical centre agrees with the original G57 centre. -/
theorem omegaParallelCentreCanonicalLastStep_correct
    (L : List OmegaTheveninProfile) :
    (TreeQ.ofF (omegaParallelCentreCanonicalLastStep L) : QStar) =
      omegaParallelCentre L := by
  unfold omegaParallelCentreCanonicalLastStep omegaParallelCentre omegaWeightedCenter
  rw [RatNF.canonicalMul_represents, RatNF.canonicalInv_represents]
  rfl

theorem omegaParallelCentreCanonicalLastStep_normal
    (L : List OmegaTheveninProfile) :
    RatNF.nf (omegaParallelCentreCanonicalLastStep L) =
      omegaParallelCentreCanonicalLastStep L := by
  unfold omegaParallelCentreCanonicalLastStep
  exact RatNF.canonicalMul_idempotent
    ((TreeQ.ofF (RatNF.canonicalInv
      (omegaWeightedTotal L (fun P => P.conductance))) : QStar))
    (omegaWeightedMoment L (fun P => P.conductance) (fun P => P.source))

/-- Normalize the voltage drop after negation and addition. -/
def omegaTheveninDropCanonical (x source : QStar) : Frac :=
  RatNF.canonicalAdd x
    ((TreeQ.ofF (RatNF.canonicalNeg source)) : QStar)

theorem omegaTheveninDropCanonical_correct (x source : QStar) :
    (TreeQ.ofF (omegaTheveninDropCanonical x source) : QStar) =
      x + -source := by
  unfold omegaTheveninDropCanonical
  rw [RatNF.canonicalAdd_represents, RatNF.canonicalNeg_represents]

/-- Evaluate the full quadratic profile with canonicalized intermediate
    drop, square, weighted square, and residual sum. The residual term is
    deliberately retained. This is an alternative evaluator, not a new
    definition of the variational response. -/
def omegaTheveninEnergyCanonical
    (P : OmegaTheveninProfile) (x : QStar) : Frac :=
  let drop : QStar := TreeQ.ofF (omegaTheveninDropCanonical x P.source)
  let square : QStar := TreeQ.ofF (RatNF.canonicalMul drop drop)
  let weighted : QStar := TreeQ.ofF (RatNF.canonicalMul P.conductance square)
  RatNF.canonicalAdd P.residual weighted

/-- Exact value agreement with the existing three-component G57 profile. -/
theorem omegaTheveninEnergyCanonical_correct
    (P : OmegaTheveninProfile) (x : QStar) :
    (TreeQ.ofF (omegaTheveninEnergyCanonical P x) : QStar) =
      omegaTheveninEnergy P x := by
  unfold omegaTheveninEnergyCanonical omegaTheveninEnergy
  simp only [RatNF.canonicalAdd_represents,
    RatNF.canonicalMul_represents, omegaTheveninDropCanonical_correct]

theorem omegaTheveninEnergyCanonical_normal
    (P : OmegaTheveninProfile) (x : QStar) :
    RatNF.nf (omegaTheveninEnergyCanonical P x) =
      omegaTheveninEnergyCanonical P x := by
  unfold omegaTheveninEnergyCanonical
  exact RatNF.canonicalAdd_idempotent P.residual _

end Rootless
end LocalStar
