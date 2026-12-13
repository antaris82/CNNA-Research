import Rootless_Global.G227GreenDipoleAnchorInvariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaGreenFourPointPolarization
    (anchor x y z w : OmegaNode TreeN.zero) : QStar :=
  (omegaGreenDipoleQuadratic anchor x z +
    omegaGreenDipoleQuadratic anchor y w) +
    -(omegaGreenDipoleQuadratic anchor x w +
      omegaGreenDipoleQuadratic anchor y z)

theorem omegaGreenFourPointPolarization_distance
    (a x y z w : OmegaNode TreeN.zero) :
    omegaGreenFourPointPolarization a x y z w =
      (natCast (omegaComputedDistance x z) +
        natCast (omegaComputedDistance y w)) +
      -(natCast (omegaComputedDistance x w) +
        natCast (omegaComputedDistance y z)) := by
  unfold omegaGreenFourPointPolarization
  simp only [omegaGreenDipoleQuadratic_eq_distance]

theorem omegaGreenFourPointPolarization_anchor_independent
    (a b x y z w : OmegaNode TreeN.zero) :
    omegaGreenFourPointPolarization a x y z w =
      omegaGreenFourPointPolarization b x y z w := by
  rw [omegaGreenFourPointPolarization_distance a,
    omegaGreenFourPointPolarization_distance b]

theorem omegaGreenFourPointPolarization_left_degenerate
    (a x z w : OmegaNode TreeN.zero) :
    omegaGreenFourPointPolarization a x x z w = 𝟘 := by
  rw [omegaGreenFourPointPolarization_distance]
  rw [add_comm (natCast (omegaComputedDistance x w) : QStar)
    (natCast (omegaComputedDistance x z) : QStar)]
  exact add_neg_cancel _

theorem omegaGreenFourPointPolarization_right_degenerate
    (a x y z : OmegaNode TreeN.zero) :
    omegaGreenFourPointPolarization a x y z z = 𝟘 := by
  rw [omegaGreenFourPointPolarization_distance]
  exact add_neg_cancel _

end Rootless
end LocalStar
