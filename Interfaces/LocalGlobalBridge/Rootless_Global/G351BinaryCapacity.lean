import Rootless_Global.G283ConstructiveSqrtFive
import Rootless_Global.G0bEnergyDomain
import Foundation.OrderEstimates

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaBinary_capacity_step (a b c : QStar) :
    a * a ≤ ((a + -b) * (a + -b) + b * b) +
      ((a + -c) * (a + -c) + c * c) := by
  have h1 := Energy.edge_upper (-b) (a + -b)
  have h2 := Energy.edge_upper (-c) (a + -c)
  rw [neg_neg, add_assoc, neg_add_cancel, add_zero, neg_mul_neg] at h1 h2
  have h := add_le_add h1 h2
  have h' := mul_le_mul_of_nonneg_left omegaHalfQ_nonneg h
  rw [omegaHalfQ_double] at h'
  rw [two_mul', two_mul', two_mul', two_mul'] at h'
  have he : ((a + -b) * (a + -b) + (a + -b) * (a + -b) + (b * b + b * b)) +
      ((a + -c) * (a + -c) + (a + -c) * (a + -c) + (c * c + c * c)) =
      (((a + -b) * (a + -b) + b * b) + ((a + -c) * (a + -c) + c * c)) +
      (((a + -b) * (a + -b) + b * b) + ((a + -c) * (a + -c) + c * c)) := by
    simp only [add_assoc, add_comm, add_left_comm]
  rw [he, omegaHalfQ_double] at h'
  exact h'

inductive OmegaBinaryCapacityTrial : Type where
  | vacant : OmegaBinaryCapacityTrial
  | node : QStar → OmegaBinaryCapacityTrial → OmegaBinaryCapacityTrial → OmegaBinaryCapacityTrial

def omegaBinaryCapacityValue : OmegaBinaryCapacityTrial → QStar
  | .vacant => 𝟘
  | .node a _ _ => a

def omegaBinaryCapacityEnergy : OmegaBinaryCapacityTrial → QStar
  | .vacant => 𝟘
  | .node a L R =>
      ((a + -omegaBinaryCapacityValue L) * (a + -omegaBinaryCapacityValue L) +
        omegaBinaryCapacityEnergy L) +
      ((a + -omegaBinaryCapacityValue R) * (a + -omegaBinaryCapacityValue R) +
        omegaBinaryCapacityEnergy R)

theorem omegaBinaryCapacity_lower (T : OmegaBinaryCapacityTrial) :
    omegaBinaryCapacityValue T * omegaBinaryCapacityValue T ≤ omegaBinaryCapacityEnergy T := by
  induction T with
  | vacant =>
    change (𝟘 : QStar) * 𝟘 ≤ 𝟘
    rw [mul_zero]
    exact le_refl _
  | node a L R ihL ihR =>
    change a * a ≤
      ((a + -omegaBinaryCapacityValue L) * (a + -omegaBinaryCapacityValue L) +
        omegaBinaryCapacityEnergy L) +
      ((a + -omegaBinaryCapacityValue R) * (a + -omegaBinaryCapacityValue R) +
        omegaBinaryCapacityEnergy R)
    exact le_trans (omegaBinary_capacity_step a (omegaBinaryCapacityValue L)
      (omegaBinaryCapacityValue R))
      (add_le_add
        (add_le_add_left ((a + -omegaBinaryCapacityValue L) *
          (a + -omegaBinaryCapacityValue L)) ihL)
        (add_le_add_left ((a + -omegaBinaryCapacityValue R) *
          (a + -omegaBinaryCapacityValue R)) ihR))

theorem omegaBinaryCapacity_two_edges_nodup
    (v : OmegaNode TreeN.zero) (c d : TreeN) (hcd : c ≠ d) :
    NodupL [(v, c), (v, d)] := by
  constructor
  · intro h
    change (v, c) = (v, d) ∨ False at h
    exact hcd (congrArg Prod.snd (h.resolve_right (fun x => x)))
  · constructor
    · intro h
      exact h
    · trivial

theorem omegaBinaryCapacity_omega_local
    (U : OmegaNode TreeN.zero → QStar) (v : OmegaNode TreeN.zero)
    (c d : TreeN) :
    U v * U v ≤ omegaEnergyOn TreeN.zero U [(v, c), (v, d)] +
      (U (omegaStep TreeN.zero v c) * U (omegaStep TreeN.zero v c) +
        U (omegaStep TreeN.zero v d) * U (omegaStep TreeN.zero v d)) := by
  have h := omegaBinary_capacity_step (U v)
    (U (omegaStep TreeN.zero v c)) (U (omegaStep TreeN.zero v d))
  change U v * U v ≤
    ((U v + -U (omegaStep TreeN.zero v c)) * (U v + -U (omegaStep TreeN.zero v c)) +
      ((U v + -U (omegaStep TreeN.zero v d)) * (U v + -U (omegaStep TreeN.zero v d)) + 𝟘)) +
      (U (omegaStep TreeN.zero v c) * U (omegaStep TreeN.zero v c) +
        U (omegaStep TreeN.zero v d) * U (omegaStep TreeN.zero v d))
  rw [add_zero]
  simpa only [add_assoc, add_comm, add_left_comm] using h

end Rootless
end LocalStar
