import Rootless_Global.G527HaarDirectedUnion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarStageEnergy (b : TreeN) (x : OmegaHaarBalancedStage b) : TreeR QStar :=
  omegaHaarFormEnergyValue (natCast_pos (TreeN.zero_lt_succ (TreeN.succ b)))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) x.val

theorem omegaHaarStageEnergy_exact (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarStagePotential root b x)) (omegaHaarStageEnergy b x) := by
  have h := omegaHaarRealLift_energy_exact b root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) x.val
  rw [x.property] at h
  exact h

theorem omegaHaarStageEnergy_compatible (root : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (x : OmegaHaarBalancedStage b) :
    omegaHaarStageEnergy d (omegaHaarStageTransfer root b d x) = omegaHaarStageEnergy b x := by
  have hx := omegaHaarStageEnergy_exact root b x
  have hy := omegaHaarStageEnergy_exact root d (omegaHaarStageTransfer root b d x)
  rw [omegaHaarStageTransfer_preservesPotential root b d h x] at hy
  exact TreeR.le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)

def omegaHaarDirectedUnion_energy (root : OmegaNode TreeN.zero) : OmegaHaarDirectedUnion root → TreeR QStar :=
  omegaHaarDirectedUnion_descend root omegaHaarStageEnergy (omegaHaarStageEnergy_compatible root)

theorem omegaHaarDirectedUnion_energy_include (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    omegaHaarDirectedUnion_energy root (omegaHaarDirectedUnion_include root b x) = omegaHaarStageEnergy b x := rfl

theorem omegaHaarDirectedUnion_energy_exact (root : OmegaNode TreeN.zero) (a : OmegaHaarDirectedUnion root) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarDirectedUnion_potential root a)) (omegaHaarDirectedUnion_energy root a) := by
  induction a using Quotient.ind with
  | _ x => exact omegaHaarStageEnergy_exact root x.1 x.2

end Rootless
end LocalStar
