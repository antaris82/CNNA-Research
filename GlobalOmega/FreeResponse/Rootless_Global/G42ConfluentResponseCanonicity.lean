import Rootless_Global.G41ConfluentTwoTerminalUniqueness
import Rootless_Global.G27BalancedCenterUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Reversing the two terminal vertices exchanges the arms of a primitive
    confluent certificate, without changing its common predecessor. -/
def omegaConfluentPath_reverse
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v) :
    OmegaConfluentPath v u :=
  { meet := p.meet
    leftLength := p.rightLength
    rightLength := p.leftLength
    leftAt := p.rightAt
    rightAt := p.leftAt
    minimal := fun root hv hu => p.minimal root hu hv }

/-- The finite graph distance is symmetric; it is not a primitive weight. -/
theorem omegaConfluentDistance_symmetric
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v) :
    omegaConfluentDistance (omegaConfluentPath_reverse u v p) =
      omegaConfluentDistance p := by
  unfold omegaConfluentDistance omegaConfluentPath_reverse
  exact TreeN.add_comm p.rightLength p.leftLength

/-- Any two finite search certificates for the same terminal pair give
    exactly the same rational free energy. -/
theorem omegaConfluentSeriesEnergy_certificateIndependent
    (u v : OmegaNode TreeN.zero)
    (p q : OmegaConfluentPath u v) (a b : QStar) :
    omegaConfluentSeriesEnergy p a b =
      omegaConfluentSeriesEnergy q a b := by
  unfold omegaConfluentSeriesEnergy
  rw [omegaConfluentDistance_unique u v p q]

/-- More strongly, the global minimizer itself does not depend on the
    finite search depth or the chosen common-ancestor certificate. -/
theorem omegaConfluentSeriesPotential_certificateIndependent
    (u v : OmegaNode TreeN.zero)
    (p q : OmegaConfluentPath u v) (hne : u ≠ v)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaConfluentSeriesPotential u v p (g u) (g v) =
      omegaConfluentSeriesPotential u v q (g u) (g v) := by
  have hq := omegaFiniteFreeResponse_confluentPair u v q hne g
  exact (omegaFiniteFreeResponse_confluentPair_unique u v p hne g
    (omegaConfluentSeriesPotential u v q (g u) (g v))
    (omegaConfluentSeriesEnergy q (g u) (g v)) hq).1.symm

/-- The independently constructed free-response energy is symmetric in
    the two terminal labels (and their prescribed potential values). -/
theorem omegaConfluentSeriesEnergy_terminalSymmetric
    (u v : OmegaNode TreeN.zero) (p : OmegaConfluentPath u v)
    (a b : QStar) :
    omegaConfluentSeriesEnergy p a b =
      omegaConfluentSeriesEnergy (omegaConfluentPath_reverse u v p) b a := by
  unfold omegaConfluentSeriesEnergy
  rw [omegaConfluentDistance_symmetric]
  exact congrArg (fun x : QStar =>
    inv (natCast (omegaConfluentDistance p)) * x)
    (omegaSquareDifference_symm a b)

end Rootless
end LocalStar
