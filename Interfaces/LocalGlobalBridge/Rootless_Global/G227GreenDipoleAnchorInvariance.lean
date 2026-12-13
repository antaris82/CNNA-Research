import Rootless_Global.G212ObserverGreenMetric

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Quadratic Green response for the balanced two-terminal unit dipole.
    Its four entries are the actual global Green columns, not an
    independently chosen metric. -/
def omegaGreenDipoleQuadratic
    (a x y : OmegaNode TreeN.zero) : QStar :=
  (omegaGreenUnitColumn a x x + omegaGreenUnitColumn a y y) +
    -(omegaGreenUnitColumn a x y + omegaGreenUnitColumn a x y)

/-- G200 recovers the primitive pair resistance from the global Green data. -/
theorem omegaGreenDipoleQuadratic_eq_distance
    (a x y : OmegaNode TreeN.zero) :
    omegaGreenDipoleQuadratic a x y =
      natCast (omegaComputedDistance x y) := by
  exact (omegaGreen_recovers_terminal_distance a x y).symm

/-- Gauge/anchor invariance holds for the actual two-terminal Green response. -/
theorem omegaGreenDipoleQuadratic_anchor_independent
    (a p x y : OmegaNode TreeN.zero) :
    omegaGreenDipoleQuadratic a x y =
      omegaGreenDipoleQuadratic p x y := by
  calc
    omegaGreenDipoleQuadratic a x y =
        natCast (omegaComputedDistance x y) :=
      omegaGreenDipoleQuadratic_eq_distance a x y
    _ = omegaGreenDipoleQuadratic p x y :=
      (omegaGreenDipoleQuadratic_eq_distance p x y).symm

/-- A balanced dipole with coincident terminals has zero Green energy. -/
theorem omegaGreenDipoleQuadratic_self_zero
    (a x : OmegaNode TreeN.zero) :
    omegaGreenDipoleQuadratic a x x = 𝟘 := by
  rw [omegaGreenDipoleQuadratic_eq_distance,
    omegaComputedDistance_self_zero]
  rfl

/-- Distinct observers reconstruct the same primitive two-point geometry. -/
theorem omegaGreenDipoleQuadratic_distance_reconstruction
    (a p x y : OmegaNode TreeN.zero) :
    omegaGreenDipoleQuadratic a x y =
      natCast (omegaComputedDistance x y) ∧
    omegaGreenDipoleQuadratic p x y =
      natCast (omegaComputedDistance x y) := by
  exact ⟨omegaGreenDipoleQuadratic_eq_distance a x y,
    omegaGreenDipoleQuadratic_eq_distance p x y⟩

end Rootless
end LocalStar
