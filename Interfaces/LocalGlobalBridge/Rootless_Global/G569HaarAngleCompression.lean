import Rootless_Global.G568HaarResponseCovariance
import Rootless_Global.G566HaarCommutatorEnergyBound

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarAngle (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U))

theorem omegaHaarAngle_selfAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarAngle p a d U) V =
      omegaHaarCompletion_pair p U (omegaHaarAngle p a d V) := by
  unfold omegaHaarAngle
  rw [omegaHaarCompletion_reminimize_selfAdjoint p a,omegaHaarCompletion_reminimize_selfAdjoint p d,
    omegaHaarCompletion_reminimize_selfAdjoint p a]

theorem omegaHaarAngle_pair_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p U (omegaHaarAngle p a d U) =
      omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a U)) := by
  unfold omegaHaarAngle
  rw [← omegaHaarCompletion_reminimize_selfAdjoint p a U]
  let X := omegaHaarCompletion_reminimize p a U
  change omegaHaarCompletion_pair p X (omegaHaarCompletion_reminimize p d X) = _
  calc
    _ = omegaHaarCompletion_pair p X (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p d X)) := by rw [omegaHaarCompletion_reminimize_idem]
    _ = _ := by rw [← omegaHaarCompletion_reminimize_selfAdjoint p d X,omegaHaarCompletion_pair_self]

theorem omegaHaarAngle_nonneg (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    𝟘 ≤ omegaHaarCompletion_pair p U (omegaHaarAngle p a d U) := by
  rw [omegaHaarAngle_pair_energy]
  exact omegaHaarCompletion_energy_nonneg p _

theorem omegaHaarAngle_le_identity (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p U (omegaHaarAngle p a d U) ≤ omegaHaarCompletion_pair p U U := by
  rw [omegaHaarAngle_pair_energy,omegaHaarCompletion_pair_self]
  exact TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p d _) (omegaHaarCompletion_reminimize_energy_le p a U)

theorem omegaHaarAngle_rebase (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarAngle p a d U) = omegaHaarAngle t a d (omegaHaarCompletion_rebase p t U) := by
  unfold omegaHaarAngle
  rw [omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_reminimize_rebase]

theorem omegaHaarAngle_fixed_range (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (omegaHaarAngle p a d U) = omegaHaarAngle p a d U := by
  unfold omegaHaarAngle
  rw [omegaHaarCompletion_reminimize_idem]

end Rootless
end LocalStar
