import Rootless_Global.G485HaarRealTraceNullVariation
import Rootless_Global.G488RealEnergyNearProbe

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

section
variable (b : TreeN) (root : OmegaNode TreeN.zero)
variable (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
variable (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
variable (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
variable (x : Comp (omegaHaarFormNorm _ hq hp))
variable (V : OmegaNode TreeN.zero → TreeR QStar)
variable (hV : OmegaSelectedRealDense root (omegaSelectedChildIndices (TreeN.succ b)) V)
include hV

local notation "U" => omegaHaarRealLift b root hq hp z label hl x
local notation "E" => omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)

theorem omegaHaarRealLift_variation_upper (M : TreeR QStar)
    (hM : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ M)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => U v + V v) F ≤ E + M := by
  induction x using Quotient.ind with
  | _ X => exact omegaHaarRealLiftMC_variation_upper b root hq hp _
                  (fun n => omegaHaarBalancePot_balanced hq (X.seq n)) z label hl V hV M hM F hF

theorem omegaHaarRealLift_variation_upperBound_iff (M : TreeR QStar) :
    (∀ F, NodupL F → omegaRealEnergyOn (fun v => U v + V v) F ≤ M) ↔
      (∀ F, NodupL F → omegaRealEnergyOn V F ≤ M + -E) := by
  constructor
  · intro h F hF
    apply omegaReal_le_sub_of_add_le
    rw [add_comm (omegaRealEnergyOn V F) E]
    exact omegaHaarRealLift_variation_lower b root hq hp z label hl x V hV M h F hF
  · intro h F hF
    have hh := omegaHaarRealLift_variation_upper b root hq hp z label hl x V hV (M + -E) h F hF
    rw [add_comm M (-E),← add_assoc,add_neg_cancel,zero_add] at hh
    exact hh

theorem omegaHaarRealLift_variation_recover_energy (M : TreeR QStar)
    (hM : TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => U v + V v)) M) :
    TreeR.IsLUB (OmegaRealSampleEnergySet V) (M + -E) := by
  constructor
  · intro a ha
    obtain ⟨F,hF,rfl⟩ := ha
    exact (omegaHaarRealLift_variation_upperBound_iff b root hq hp z label hl x V hV M).mp
      (fun G hG => hM.1 _ ⟨G,hG,rfl⟩) F hF
  · intro N hN
    have hv : ∀ F, NodupL F → omegaRealEnergyOn V F ≤ (E + N) + -E := by
      intro F hF
      have he : (E + N) + -E = N := by rw [add_right_comm,add_neg_cancel,zero_add]
      rw [he]
      exact hN _ ⟨F,hF,rfl⟩
    have hw := (omegaHaarRealLift_variation_upperBound_iff b root hq hp z label hl x V hV (E+N)).mpr hv
    have hm := hM.2 (E+N) (fun a ha => by
      obtain ⟨F,hF,rfl⟩ := ha
      exact hw F hF)
    have h := TreeR.add_le_add_right (-E) hm
    rw [add_right_comm E N (-E),add_neg_cancel,zero_add] at h
    exact h

end

theorem omegaHaarRealLift_sameTrace_unique_nearProbes (b : TreeN) (root : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hpos : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp))
    (W : OmegaNode TreeN.zero → TreeR QStar)
    (hW : OmegaRealCylinderTraceOf hq root W (omegaHaarFormEmbed hq hp (omegaHaarFormBalanceProjection hq hp x)))
    (hout : ∀ v, ¬ OmegaInCone TreeN.zero root v → W v + -omegaHaarRealLift b root hq hp z label hl x v = 𝟘)
    (hside : OmegaRealSelectedSideConstant root (omegaSelectedChildIndices (TreeN.succ b))
      (fun v => W v + -omegaHaarRealLift b root hq hp z label hl x v))
    (M : TreeR QStar) (hM : ∀ F, NodupL F → omegaRealEnergyOn W F ≤ M)
    (hn : OmegaRealEnergyNearProbes W M)
    (hle : M ≤ omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp x)) :
    W = omegaHaarRealLift b root hq hp z label hl x := by
  have htail := omegaRealTailTight_add W (fun v => -omegaHaarRealLift b root hq hp z label hl x v)
    (omegaRealEnergyNearProbes_tailTight W M hM hn)
    (omegaRealTailTight_neg _ (omegaHaarRealLift_tailTight b root hq hp z label hl x))
  exact omegaHaarRealLift_sameTrace_unique b root hq hp hpos z label hl x W hW hout hside htail
    (fun F hF => TreeR.le_trans (hM F hF) hle)

end Rootless
end LocalStar
