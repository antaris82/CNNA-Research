import Rootless_Global.G103InfiniteBranchMean
import Rootless_Global.G216InfiniteChildEscape

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaEqualChildFamily_mean
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ k, InL k cs)
    (U : OmegaNode TreeN.zero → QStar) (c : QStar)
    (hc : ∀ k, InL k cs → U (omegaStep TreeN.zero v k) = c) :
    omegaFiniteMean cs (fun k => U (omegaStep TreeN.zero v k)) = c := by
  calc
    omegaFiniteMean cs (fun k => U (omegaStep TreeN.zero v k)) =
        omegaFiniteMean cs (fun _ => c) := by
      unfold omegaFiniteMean
      rw [show sumL cs (fun k => U (omegaStep TreeN.zero v k)) =
        sumL cs (fun _ => c) from (by
          apply sumL_congr
          intro k hk
          exact hc k hk)]
    _ = c := omegaFiniteMean_constant_of_nonempty cs hne c

theorem omegaEqualChildFamily_energy_bound
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ k, InL k cs) (hcs : NodupL cs)
    (U : OmegaNode TreeN.zero → QStar) (c E : QStar)
    (hc : ∀ k, InL k cs → U (omegaStep TreeN.zero v k) = c)
    (hE : omegaEnergyBound TreeN.zero U E) :
    natCast (countL cs) * ((U v + -c) * (U v + -c)) ≤ E := by
  have h := omegaSiblingMeanDrop_energyBound v cs hne hcs U E hE
  rw [omegaEqualChildFamily_mean v cs hne U c hc] at h
  exact h

theorem omegaAllChildrenEqual_finite_energy_bound
    (v : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (c E : QStar)
    (hc : ∀ k : TreeN, U (omegaStep TreeN.zero v k) = c)
    (hE : omegaEnergyBound TreeN.zero U E)
    (cs : List TreeN) (hne : ∃ k, InL k cs) (hcs : NodupL cs) :
    natCast (countL cs) * ((U v + -c) * (U v + -c)) ≤ E :=
  omegaEqualChildFamily_energy_bound v cs hne hcs U c E
    (fun k _ => hc k) hE

end Rootless
end LocalStar
