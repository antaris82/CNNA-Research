import Rootless_Global.G194AnchoredGreenDualReconstruction
import Rootless_Global.G48ComputedDistanceCovariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The diagonal of the *actual*, unit-current Green column is the
    primitive graph distance to the chosen anchor. This is not the
    unproved off-diagonal Gromov-product identity. -/
theorem omegaGreenUnitColumn_diagonal_distance
    (anchor target : OmegaNode TreeN.zero) (_hne : anchor ≠ target) :
    omegaGreenUnitColumn anchor target target =
      natCast (omegaComputedDistance anchor target) := by
  have htrace := (omegaComputedPair_isFreeResponse anchor target
    (omegaTerminalImpulse target)).1 target (Or.inr (Or.inl rfl))
  have hvalue : omegaComputedPairPotential anchor target
      (omegaTerminalImpulse target) target = (𝟙 : QStar) := by
    rw [omegaTerminalImpulse_self] at htrace
    exact htrace
  change natCast (omegaComputedDistance anchor target) *
      omegaComputedPairPotential anchor target
        (omegaTerminalImpulse target) target =
      natCast (omegaComputedDistance anchor target)
  rw [hvalue, mul_one]

/-- Strict positivity of the diagonal for distinct terminals follows
    from positivity of the primitive path length, not from a newly
    postulated positive Green kernel. -/
theorem omegaGreenUnitColumn_diagonal_pos
    (anchor target : OmegaNode TreeN.zero) (hne : anchor ≠ target) :
    (𝟘 : QStar) < omegaGreenUnitColumn anchor target target := by
  rw [omegaGreenUnitColumn_diagonal_distance anchor target hne]
  exact omegaComputedDistance_cast_positive anchor target hne

/-- Interchanging the two endpoints preserves the diagonal value,
    although the two anchored potentials are different functions. -/
theorem omegaGreenUnitColumn_diagonal_reverse
    (anchor target : OmegaNode TreeN.zero) (hne : anchor ≠ target) :
    omegaGreenUnitColumn anchor target target =
      omegaGreenUnitColumn target anchor anchor := by
  rw [omegaGreenUnitColumn_diagonal_distance anchor target hne,
    omegaGreenUnitColumn_diagonal_distance target anchor (Ne.symm hne),
    omegaComputedDistance_symmetric anchor target]

/-- The full potential drop of the Green column from target to anchor
    is exactly the primitive graph distance. -/
theorem omegaGreenUnitColumn_terminal_drop
    (anchor target : OmegaNode TreeN.zero) (hne : anchor ≠ target) :
    omegaGreenUnitColumn anchor target target +
      -omegaGreenUnitColumn anchor target anchor =
        natCast (omegaComputedDistance anchor target) := by
  rw [omegaGreenUnitColumn_diagonal_distance anchor target hne,
    omegaGreenUnitColumn_anchor_zero anchor target hne,
    neg_zero, add_zero]

end Rootless
end LocalStar
