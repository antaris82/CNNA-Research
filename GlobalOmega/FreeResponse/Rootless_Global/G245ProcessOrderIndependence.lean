import Rootless_Global.G244StateAndProcess

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaProcessStepEnergy_nonneg
    (F : List (OmegaOrientedEdge TreeN.zero))
    (steps : List (OmegaNode TreeN.zero → QStar)) :
    𝟘 ≤ omegaProcessStepEnergy F steps := by
  unfold omegaProcessStepEnergy
  apply sumL_nonneg
  intro D _
  exact omegaEnergyOn_nonneg TreeN.zero D F

theorem omegaProcess_two_step_end_swap
    (U D W : OmegaNode TreeN.zero → QStar) :
    omegaProcessEnd [D, W] U = omegaProcessEnd [W, D] U := by
  funext x
  change U x + D x + W x = U x + W x + D x
  calc
    U x + D x + W x = U x + (D x + W x) :=
      add_assoc _ _ _
    _ = U x + (W x + D x) :=
      congrArg (fun t : QStar => U x + t) (add_comm _ _)
    _ = U x + W x + D x := (add_assoc _ _ _).symm

theorem omegaProcess_two_step_stepEnergy_swap
    (F : List (OmegaOrientedEdge TreeN.zero))
    (D W : OmegaNode TreeN.zero → QStar) :
    omegaProcessStepEnergy F [D, W] =
      omegaProcessStepEnergy F [W, D] := by
  change omegaEnergyOn TreeN.zero D F +
      (omegaEnergyOn TreeN.zero W F + 𝟘) =
    omegaEnergyOn TreeN.zero W F +
      (omegaEnergyOn TreeN.zero D F + 𝟘)
  rw [add_zero, add_zero]
  exact add_comm _ _

theorem omegaProcess_two_step_energyChange_swap
    (F : List (OmegaOrientedEdge TreeN.zero))
    (U D W : OmegaNode TreeN.zero → QStar) :
    omegaProcessEnergyChange F [D, W] U =
      omegaProcessEnergyChange F [W, D] U := by
  calc
    omegaProcessEnergyChange F [D, W] U =
        omegaEnergyOn TreeN.zero (omegaProcessEnd [D, W] U) F +
          -omegaEnergyOn TreeN.zero U F :=
      omegaProcessEnergyChange_endpoints F [D, W] U
    _ = omegaEnergyOn TreeN.zero (omegaProcessEnd [W, D] U) F +
          -omegaEnergyOn TreeN.zero U F := by
      rw [omegaProcess_two_step_end_swap]
    _ = omegaProcessEnergyChange F [W, D] U :=
      (omegaProcessEnergyChange_endpoints F [W, D] U).symm

end Rootless
end LocalStar
