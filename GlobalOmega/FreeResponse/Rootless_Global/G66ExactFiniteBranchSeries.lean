import Rootless_Global.G65ExactSeriesEnergy
import Rootless_Global.G64PinnedProfilePositivity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteBranch_extend_energy (t : OmegaFiniteBranch) (x : QStar) :
    omegaTheveninEnergy (omegaFiniteBranchProfile (.extend t)) x =
      omegaSeriesEnergy (omegaFiniteBranchProfile t) x
        (omegaSeriesOptimalNode (omegaFiniteBranchProfile t) x) := by
  change omegaTheveninEnergy (omegaSeriesReducedProfile
      (omegaFiniteBranchProfile t)) x =
    omegaSeriesEnergy (omegaFiniteBranchProfile t) x
      (omegaSeriesOptimalNode (omegaFiniteBranchProfile t) x)
  exact omegaSeriesReducedProfile_energy _ x
    (le_of_lt (omegaFiniteBranchProfile_pos t))

theorem omegaFiniteBranch_extend_min (t : OmegaFiniteBranch) (x z : QStar) :
    omegaTheveninEnergy (omegaFiniteBranchProfile (.extend t)) x ≤
      omegaSeriesEnergy (omegaFiniteBranchProfile t) x z := by
  rw [omegaFiniteBranch_extend_energy t x]
  exact omegaSeriesOptimalNode_min _ x z
    (le_of_lt (omegaFiniteBranchProfile_pos t))

theorem omegaPinnedBranch_extend_energy (t : OmegaPinnedFiniteBranch) (x : QStar) :
    omegaTheveninEnergy (omegaPinnedBranchProfile (.extend t)) x =
      omegaSeriesEnergy (omegaPinnedBranchProfile t) x
        (omegaSeriesOptimalNode (omegaPinnedBranchProfile t) x) := by
  change omegaTheveninEnergy (omegaSeriesReducedProfile
      (omegaPinnedBranchProfile t)) x =
    omegaSeriesEnergy (omegaPinnedBranchProfile t) x
      (omegaSeriesOptimalNode (omegaPinnedBranchProfile t) x)
  exact omegaSeriesReducedProfile_energy _ x
    (le_of_lt (omegaPinnedBranchProfile_pos t))

theorem omegaPinnedBranch_extend_min (t : OmegaPinnedFiniteBranch)
    (x z : QStar) :
    omegaTheveninEnergy (omegaPinnedBranchProfile (.extend t)) x ≤
      omegaSeriesEnergy (omegaPinnedBranchProfile t) x z := by
  rw [omegaPinnedBranch_extend_energy t x]
  exact omegaSeriesOptimalNode_min _ x z
    (le_of_lt (omegaPinnedBranchProfile_pos t))

theorem omegaPinnedBranch_extend_unique (t : OmegaPinnedFiniteBranch)
    (x z : QStar)
    (hopt : omegaSeriesEnergy (omegaPinnedBranchProfile t) x z ≤
      omegaTheveninEnergy (omegaPinnedBranchProfile (.extend t)) x) :
    z = omegaSeriesOptimalNode (omegaPinnedBranchProfile t) x := by
  rw [omegaPinnedBranch_extend_energy t x] at hopt
  exact omegaSeriesOptimalNode_unique _ x z
    (le_of_lt (omegaPinnedBranchProfile_pos t)) hopt

end Rootless
end LocalStar
