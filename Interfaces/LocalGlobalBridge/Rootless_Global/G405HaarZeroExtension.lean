import Rootless_Global.G398LevelHaarForm

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCylinderLevelDetail_lift_zero (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q n) :
    omegaCylinderLevelDetail q n (omegaCylinderLevelLift q n f) = fun _ => 𝟘 := by
  unfold omegaCylinderLevelDetail
  rw [omegaCylinderLevelMean_lift q n hq f]
  funext w
  exact add_neg_cancel _

theorem omegaLevelHaarAnalyze_lift_components (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q n) :
    omegaCylinderLevelMean q n (omegaCylinderLevelLift q n f) = f ∧
    omegaCylinderLevelDetail q n (omegaCylinderLevelLift q n f) = fun _ => 𝟘 :=
  ⟨omegaCylinderLevelMean_lift q n hq f, omegaCylinderLevelDetail_lift_zero q n hq f⟩

def omegaLevelHaarLift (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C : OmegaLevelHaarCode q n) : OmegaLevelHaarCode q (TreeN.succ n) :=
  omegaLevelHaarAnalyze q hq (TreeN.succ n) (omegaCylinderLevelLift q n (omegaLevelHaarSynth C))

theorem omegaLevelHaarLift_isometry (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaLevelHaarCode q n) :
    omegaLevelHaarPair (omegaLevelHaarLift q n hq C) (omegaLevelHaarLift q n hq D) =
      omegaLevelHaarPair C D := by
  rw [← omegaLevelHaarPair_synth q hq (TreeN.succ n), ← omegaLevelHaarPair_synth q hq n]
  unfold omegaLevelHaarLift
  rw [omegaLevelHaarSynth_analyze, omegaLevelHaarSynth_analyze]
  exact omegaCylinderLevelLift_isometry q n hq _ _

end Rootless
end LocalStar
