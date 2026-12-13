import Rootless_Global.G285TrackedPairFiniteEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaPinnedRealStrongConverges_sub
    {a : OmegaNode TreeN.zero}
    (V W : TreeN → OmegaPinnedRealEnergyCarrier a)
    (A B : OmegaPinnedRealEnergyCarrier a)
    (hA : OmegaPinnedRealStrongConverges V A)
    (hB : OmegaPinnedRealStrongConverges W B) :
    OmegaPinnedRealStrongConverges
      (fun n => omegaPinnedRealAdd (V n) (omegaPinnedRealNeg (W n)))
      (omegaPinnedRealAdd A (omegaPinnedRealNeg B)) := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨N₁, hN₁⟩ := hA j
  obtain ⟨N₂, hN₂⟩ := hB j
  refine ⟨TreeN.maxN N₁ N₂, ?_⟩
  intro n hn F hF
  have hn₁ : TreeN.PathLE N₁ n :=
    TreeN.le_trans (TreeN.le_maxN_left N₁ N₂) hn
  have hn₂ : TreeN.PathLE N₂ n :=
    TreeN.le_trans (TreeN.le_maxN_right N₁ N₂) hn
  change omegaRealEnergyOn
    (fun v => (A.potential v + -B.potential v) +
      -((V n).potential v + -(W n).potential v)) F ≤ _
  have hf : (fun v => (A.potential v + -B.potential v) +
      -((V n).potential v + -(W n).potential v)) =
    (fun v => (A.potential v + -(V n).potential v) +
      -(B.potential v + -(W n).potential v)) := by
    funext v
    rw [neg_add, neg_neg, neg_add, neg_neg, add_add_add_comm]
  rw [hf]
  have ht := omegaRealEnergyOn_triangle
    (fun v => A.potential v + -(V n).potential v)
    (fun v => -(B.potential v + -(W n).potential v)) F
  rw [omegaRealEnergyOn_neg] at ht
  have hb := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hN₁ n hn₁ F hF))
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hN₂ n hn₂ F hF))
  have he := TreeR.le_trans ht hb
  rw [omegaRealFourEps_shift k] at he
  exact he

theorem omegaTrackedPair_strongConverges
    (T S : OmegaTrackedRationalEnergyData) (a : OmegaNode TreeN.zero) :
    OmegaPinnedRealStrongConverges
      (fun n => omegaPinnedRealAdd (omegaTrackedRationalStage T a n)
        (omegaPinnedRealNeg (omegaTrackedRationalStage S a n)))
      (omegaPinnedRealAdd (omegaTrackedRationalLimit T a)
        (omegaPinnedRealNeg (omegaTrackedRationalLimit S a))) :=
  omegaPinnedRealStrongConverges_sub
    (omegaTrackedRationalStage T a) (omegaTrackedRationalStage S a)
    (omegaTrackedRationalLimit T a) (omegaTrackedRationalLimit S a)
    (omegaTrackedRationalLimit_strongConverges T a)
    (omegaTrackedRationalLimit_strongConverges S a)

end Rootless
end LocalStar
