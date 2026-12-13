import Rootless_Global.G351BinaryCapacity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaBinaryBoundaryValue (b : QStar) : OmegaBinaryCapacityTrial → QStar
  | .vacant => b
  | .node a _ _ => a

def omegaBinaryBoundaryEnergy (b : QStar) : OmegaBinaryCapacityTrial → QStar
  | .vacant => 𝟘
  | .node a L R =>
      ((a + -omegaBinaryBoundaryValue b L) * (a + -omegaBinaryBoundaryValue b L) +
        omegaBinaryBoundaryEnergy b L) +
      ((a + -omegaBinaryBoundaryValue b R) * (a + -omegaBinaryBoundaryValue b R) +
        omegaBinaryBoundaryEnergy b R)

def omegaBinaryBoundaryShift (b : QStar) : OmegaBinaryCapacityTrial → OmegaBinaryCapacityTrial
  | .vacant => .vacant
  | .node a L R => .node (a + -b) (omegaBinaryBoundaryShift b L) (omegaBinaryBoundaryShift b R)

theorem omegaBinaryBoundaryShift_value (b : QStar) (T : OmegaBinaryCapacityTrial) :
    omegaBinaryCapacityValue (omegaBinaryBoundaryShift b T) =
      omegaBinaryBoundaryValue b T + -b := by
  cases T with
  | vacant =>
    change (𝟘 : QStar) = b + -b
    rw [add_neg_cancel]
  | node a L R => rfl

theorem omegaBinaryBoundaryShift_energy (b : QStar) (T : OmegaBinaryCapacityTrial) :
    omegaBinaryCapacityEnergy (omegaBinaryBoundaryShift b T) =
      omegaBinaryBoundaryEnergy b T := by
  induction T with
  | vacant => rfl
  | node a L R ihL ihR =>
    change (((a + -b) + -omegaBinaryCapacityValue (omegaBinaryBoundaryShift b L)) *
      ((a + -b) + -omegaBinaryCapacityValue (omegaBinaryBoundaryShift b L)) +
        omegaBinaryCapacityEnergy (omegaBinaryBoundaryShift b L)) +
      (((a + -b) + -omegaBinaryCapacityValue (omegaBinaryBoundaryShift b R)) *
      ((a + -b) + -omegaBinaryCapacityValue (omegaBinaryBoundaryShift b R)) +
        omegaBinaryCapacityEnergy (omegaBinaryBoundaryShift b R)) = _
    rw [omegaBinaryBoundaryShift_value, omegaBinaryBoundaryShift_value, ihL, ihR,
      CRing.sub_sub_sub_cancel, CRing.sub_sub_sub_cancel]
    rfl

theorem omegaBinaryBoundaryCapacity_lower (b : QStar) (T : OmegaBinaryCapacityTrial) :
    (omegaBinaryBoundaryValue b T + -b) * (omegaBinaryBoundaryValue b T + -b) ≤
      omegaBinaryBoundaryEnergy b T := by
  have h := omegaBinaryCapacity_lower (omegaBinaryBoundaryShift b T)
  rw [omegaBinaryBoundaryShift_value, omegaBinaryBoundaryShift_energy] at h
  exact h

end Rootless
end LocalStar
