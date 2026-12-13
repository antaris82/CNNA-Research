import Rootless_Global.G15FiniteVariance
import Rootless_Global.G17SiblingFreeResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteSibling_netCurrent_meanShift
    (cs : List TreeN) (hne : ∃ c, InL c cs)
    (a : TreeN → QStar) (m : QStar) :
    sumL cs (fun c => m + -a c) =
      natCast (countL cs) * (m + -omegaFiniteMean cs a) := by
  have hs : sumL cs (fun c => m + -a c) =
      sumL cs (fun c =>
        (m + -omegaFiniteMean cs a) + (omegaFiniteMean cs a + -a c)) := by
    apply sumL_congr
    intro c _
    exact (CRing.sub_add_sub m (omegaFiniteMean cs a) (a c)).symm
  rw [hs, sumL_add, omegaFiniteSumConstant,
    omegaFiniteMean_balance cs hne a, add_zero]

theorem omegaFiniteSibling_netCurrent_at_free_mean
    (cs : List TreeN) (hne : ∃ c, InL c cs)
    (a : TreeN → QStar) :
    sumL cs (fun c => omegaFiniteMean cs a + -a c) = 𝟘 :=
  omegaFiniteMean_balance cs hne a

theorem omegaFiniteFullSibling_netCurrent_meanShift
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar) :
    sumL cs (fun c => m + -g (omegaStep TreeN.zero v c)) =
      natCast (countL cs) * (m + -omegaSiblingMean v cs g) := by
  exact omegaFiniteSibling_netCurrent_meanShift cs hne
    (fun c => g (omegaStep TreeN.zero v c)) m

end Rootless
end LocalStar
