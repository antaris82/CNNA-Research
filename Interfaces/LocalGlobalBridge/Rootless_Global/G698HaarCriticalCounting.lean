import Rootless_Global.G690HaarSpectralCounting

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def r182CountingTotal (b n : TreeN) : QStar :=
  𝟙 + r181HaarCumulativeCount b (TreeN.succ n)

theorem r182CountingTotal_closed (b n : TreeN) :
    r182CountingTotal b n = omegaWordLevelCount (TreeN.succ b) (TreeN.succ n) := by
  unfold r182CountingTotal
  rw [r181HaarCumulativeCount_closed,← add_assoc,add_comm (𝟙 : QStar),add_assoc,add_neg_cancel,add_zero]

theorem r182CountingTotal_rate (b n : TreeN) :
    natCast b * r182CountingTotal b n = omegaHaarEnergyRate (TreeN.succ b) (TreeN.succ n) := by
  rw [r182CountingTotal_closed]
  unfold omegaHaarEnergyRate
  rw [r181Arity_difference]

theorem r182Counting_interval (b n : TreeN) (x : QStar)
    (hl : omegaHaarEnergyRate (TreeN.succ b) n ≤ x)
    (hu : x < omegaHaarEnergyRate (TreeN.succ b) (TreeN.succ n)) :
    x < natCast b * r182CountingTotal b n ∧
      natCast b * r182CountingTotal b n ≤ natCast (TreeN.succ b) * x := by
  rw [r182CountingTotal_rate]
  exact ⟨hu,by rw [r164HaarRate_step]; exact mul_le_mul_of_nonneg_left (natCast_nonneg _) hl⟩

end Rootless
end LocalStar
