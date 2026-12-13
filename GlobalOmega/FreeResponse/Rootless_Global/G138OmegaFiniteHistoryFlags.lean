import Rootless_Global.G133OmegaMarkedStarEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Scalar increment of an ordered finite-energy stage. A scalar increment
is not an operator commutator and cannot detect a nonzero closed holonomy. -/
def omegaHistoryScalarIncrement (a b : QStar) : QStar := b + -a

/-- Exactness: scalar energy increments telescope along any two-step path. -/
theorem omegaHistoryScalarIncrement_telescope (a b c : QStar) :
    omegaHistoryScalarIncrement a b + omegaHistoryScalarIncrement b c =
      omegaHistoryScalarIncrement a c := by
  change (b + -a) + (c + -b) = c + -a
  calc
    (b + -a) + (c + -b) = (c + -b) + (b + -a) := add_comm _ _
    _ = c + ((-b + b) + -a) := by
      rw [add_assoc c (-b) (b + -a), ← add_assoc (-b) b (-a)]
    _ = c + -a := by rw [neg_add_cancel, zero_add]

/-- Adding one primitive marked child contributes its full unit-edge cost. -/
theorem omegaMarkedStarEnergy_extend_one
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (c : TreeN)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaMarkedStarEnergy v (appL cs [c]) U =
      omegaMarkedStarEnergy v cs U + omegaEdgeCost TreeN.zero U (v, c) := by
  rw [omegaMarkedStarEnergy_append]
  change omegaMarkedStarEnergy v cs U +
    (omegaEdgeCost TreeN.zero U (v, c) + 𝟘) = _
  rw [add_zero]

/-- The two orders of adding marked children have the same primitive
final energy, even when their intermediate energies differ. -/
theorem omegaMarkedStarEnergy_twoOrders
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (c d : TreeN)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaMarkedStarEnergy v (appL (appL cs [c]) [d]) U =
      omegaMarkedStarEnergy v (appL (appL cs [d]) [c]) U := by
  rw [omegaMarkedStarEnergy_extend_one,
    omegaMarkedStarEnergy_extend_one,
    omegaMarkedStarEnergy_extend_one,
    omegaMarkedStarEnergy_extend_one]
  rw [add_assoc, add_assoc]
  exact congrArg (fun x : QStar => omegaMarkedStarEnergy v cs U + x)
    (add_comm (omegaEdgeCost TreeN.zero U (v, c))
      (omegaEdgeCost TreeN.zero U (v, d)))

/-- Scalar increments along the two paths agree because both depend only
on the final state. This makes them unsuitable as the sole historical J. -/
theorem omegaMarkedStarScalarHistory_confluent
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (c d : TreeN)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaHistoryScalarIncrement
      (omegaMarkedStarEnergy v cs U)
      (omegaMarkedStarEnergy v (appL cs [c]) U) +
    omegaHistoryScalarIncrement
      (omegaMarkedStarEnergy v (appL cs [c]) U)
      (omegaMarkedStarEnergy v (appL (appL cs [c]) [d]) U) =
    omegaHistoryScalarIncrement
      (omegaMarkedStarEnergy v cs U)
      (omegaMarkedStarEnergy v (appL cs [d]) U) +
    omegaHistoryScalarIncrement
      (omegaMarkedStarEnergy v (appL cs [d]) U)
      (omegaMarkedStarEnergy v (appL (appL cs [d]) [c]) U) := by
  rw [omegaHistoryScalarIncrement_telescope,
    omegaHistoryScalarIncrement_telescope,
    omegaMarkedStarEnergy_twoOrders]

end Rootless
end LocalStar
