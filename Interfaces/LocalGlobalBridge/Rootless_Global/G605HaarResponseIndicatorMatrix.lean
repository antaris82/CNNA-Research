import Rootless_Global.G602HaarActualPrefixKernel
import Rootless_Global.G443LinearHaarTrace

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

theorem r166LevelExtend_scale (q n : TreeN) (t : QStar) (f : OmegaCylinderLevelData q n) :
    omegaCylinderLevelExtend q n (fun w => t * f w) = fun w => t * omegaCylinderLevelExtend q n f w := by
  funext w
  unfold omegaCylinderLevelExtend
  by_cases hw : Word.depth w = n
  · rw [dite_eq_left hw,dite_eq_left hw]
  · rw [dite_eq_right hw,dite_eq_right hw,mul_zero]

theorem r166LevelMean_scale (q n : TreeN) (t : QStar) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaCylinderLevelMean q n (fun w => t * f w) = fun w => t * omegaCylinderLevelMean q n f w := by
  unfold omegaCylinderLevelMean
  rw [r166LevelExtend_scale]
  funext w
  change inv (natCast q) * FinSum.sumC q (fun c => t * omegaCylinderLevelExtend q (TreeN.succ n) f (c :: w.val)) =
    t * (inv (natCast q) * FinSum.sumC q (fun c => omegaCylinderLevelExtend q (TreeN.succ n) f (c :: w.val)))
  rw [FinSum.sumC_mul_left,mul_left_comm (inv (natCast q)) t]

theorem r166LevelLift_scale (q n : TreeN) (t : QStar) (f : OmegaCylinderLevelData q n) :
    omegaCylinderLevelLift q n (fun w => t * f w) = fun w => t * omegaCylinderLevelLift q n f w := by
  unfold omegaCylinderLevelLift
  rw [r166LevelExtend_scale] <;> rfl

theorem r166LevelDetail_scale (q n : TreeN) (t : QStar) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaCylinderLevelDetail q n (fun w => t * f w) = fun w => t * omegaCylinderLevelDetail q n f w := by
  unfold omegaCylinderLevelDetail
  rw [r166LevelMean_scale,r166LevelLift_scale]
  funext w
  change t * f w + -(t * omegaCylinderLevelLift q n (omegaCylinderLevelMean q n f) w) =
    t * (f w + -omegaCylinderLevelLift q n (omegaCylinderLevelMean q n f) w)
  rw [left_distrib,mul_neg]

theorem r166LevelPair_scale (q n : TreeN) (a b : QStar) (f g : OmegaCylinderLevelData q n) :
    omegaCylinderLevelPair q n (fun w => a * f w) (fun w => b * g w) = a*b * omegaCylinderLevelPair q n f g := by
  unfold omegaCylinderLevelPair
  rw [r166LevelExtend_scale,r166LevelExtend_scale]
  exact omegaCylinderPair_scale q n a b _ _

theorem r166CylinderEnergy_scale (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : QStar) (f g : OmegaCylinderLevelData q n) :
    r165CylinderEnergy q hq n (fun w => a * f w) (fun w => b * g w) = a*b * r165CylinderEnergy q hq n f g := by
  induction n with
  | nil =>
    exact (r165CylinderEnergy_base q hq _ _).trans
      ((mul_zero (a*b)).symm.trans (congrArg (fun z => a*b*z) (r165CylinderEnergy_base q hq f g).symm))
  | cons c n ih =>
    cases c
    change r165CylinderEnergy q hq (TreeN.succ n) (fun w => a * f w) (fun w => b * g w) = _
    rw [r165CylinderEnergy_step q n hq (fun w => a * f w) (fun w => b * g w)]
    erw [r165CylinderEnergy_step q n hq f g]
    rw [r166LevelMean_scale q n a f,r166LevelMean_scale q n b g,
      r166LevelDetail_scale q n a f,r166LevelDetail_scale q n b g,ih,r166LevelPair_scale,left_distrib,
      mul_left_comm (omegaHaarEnergyRate q n) (a*b)]

theorem r166CylinderEnergy_add_left (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g k : OmegaCylinderLevelData q n) :
    r165CylinderEnergy q hq n (fun w => f w + g w) k = r165CylinderEnergy q hq n f k + r165CylinderEnergy q hq n g k := by
  unfold r165CylinderEnergy
  exact (omegaHaarFiniteEnergyPair_congr (omegaHaarWordPot_analyze_add q n hq f g) (FinPot.Eqv.refl _)).trans
    (omegaHaarFiniteEnergyPair_add_left _ _ _)

theorem r166CylinderEnergy_comm (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (f g : OmegaCylinderLevelData q n) :
    r165CylinderEnergy q hq n f g = r165CylinderEnergy q hq n g f :=
  omegaHaarFiniteEnergyPair_comm _ _

theorem r166CylinderEnergy_add_right (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g k : OmegaCylinderLevelData q n) :
    r165CylinderEnergy q hq n f (fun w => g w + k w) = r165CylinderEnergy q hq n f g + r165CylinderEnergy q hq n f k := by
  exact (r166CylinderEnergy_comm q n hq f _).trans ((r166CylinderEnergy_add_left q n hq g k f).trans
    (by rw [r166CylinderEnergy_comm q n hq g f,r166CylinderEnergy_comm q n hq k f]))

theorem r166CylinderEnergy_refine (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (f g : OmegaCylinderLevelData q n) :
    r165CylinderEnergy q hq (TreeN.succ n) (omegaCylinderLevelLift q n f) (omegaCylinderLevelLift q n g) =
      r165CylinderEnergy q hq n f g := by
  change omegaHaarFiniteEnergyPair (omegaHaarWordPot (omegaLevelHaarAnalyze q hq (TreeN.succ n) (omegaCylinderLevelLift q n f)))
    (omegaHaarWordPot (omegaLevelHaarAnalyze q hq (TreeN.succ n) (omegaCylinderLevelLift q n g))) = _
  rw [omegaLevelHaarAnalyze_lift q n hq f,omegaLevelHaarAnalyze_lift q n hq g]
  exact omegaHaarFiniteEnergyPair_congr (omegaHaarWordPot_refine _) (omegaHaarWordPot_refine _)

def r166CylinderIndicator (q n : TreeN) (a : Word (Child q)) : OmegaCylinderLevelData q n :=
  omegaCylinderLevelRestrict q n (r165WordSpike a 𝟙)

theorem r166Density_scale_indicator (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) :
    (fun w => inv (omegaWordLevelCount q n) * r165CylinderDensity q n a w) = r166CylinderIndicator q n a := by
  funext w
  change inv (omegaWordLevelCount q n) * r165WordSpike a (omegaWordLevelCount q n) w.val = r165WordSpike a 𝟙 w.val
  by_cases he : w.val = a
  · rw [r165WordSpike_at _ _ _ he,r165WordSpike_at _ _ _ he,LocalStar.inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq))]
  · rw [r165WordSpike_off _ _ _ he,r165WordSpike_off _ _ _ he,mul_zero]

def r166IndicatorMatrix (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN) (a b : Word (Child q)) : QStar :=
  r165CylinderEnergy q hq n (r166CylinderIndicator q n a) (r166CylinderIndicator q n b)

theorem r166IndicatorMatrix_density (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) :
    r166IndicatorMatrix q hq n a b = (inv (omegaWordLevelCount q n) * inv (omegaWordLevelCount q n)) * r165DensityMatrix q hq n a b := by
  unfold r166IndicatorMatrix r165DensityMatrix
  rw [← r166Density_scale_indicator q n hq a,← r166Density_scale_indicator q n hq b,r166CylinderEnergy_scale]

theorem r166IndicatorMatrix_diagonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) (ha : Word.depth a = n) :
    r166IndicatorMatrix q hq n a a = (inv (omegaWordLevelCount q n) * inv (omegaWordLevelCount q n)) * r164CommonPrefixContribution q n := by
  rw [r166IndicatorMatrix_density,r165DensityMatrix_diagonal q n hq a ha]

theorem r166IndicatorMatrix_offDiagonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q))
    (ha : Word.depth a = n) (hb : Word.depth b = n) (hne : a ≠ b) :
    r166IndicatorMatrix q hq n a b = (inv (omegaWordLevelCount q n) * inv (omegaWordLevelCount q n)) *
      (-r164PrefixKernelMagnitude q (r165CommonPrefixDepth a b)) := by
  rw [r166IndicatorMatrix_density,r165DensityMatrix_offDiagonal q n hq a b ha hb hne]

def r166CylinderOperatorEntry (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN) (a b : Word (Child q)) : QStar :=
  omegaWordLevelCount q n * r166IndicatorMatrix q hq n a b

theorem r166CylinderOperatorEntry_density (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) :
    r166CylinderOperatorEntry q hq n a b = inv (omegaWordLevelCount q n) * r165DensityMatrix q hq n a b := by
  unfold r166CylinderOperatorEntry
  rw [r166IndicatorMatrix_density,← mul_assoc,← mul_assoc,
    LocalStar.mul_inv_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)),one_mul]

theorem r166CylinderOperatorEntry_offDiagonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q))
    (ha : Word.depth a = n) (hb : Word.depth b = n) (hne : a ≠ b) :
    r166CylinderOperatorEntry q hq n a b = inv (omegaWordLevelCount q n) * (-r164PrefixKernelMagnitude q (r165CommonPrefixDepth a b)) := by
  rw [r166CylinderOperatorEntry_density,r165DensityMatrix_offDiagonal q n hq a b ha hb hne]

end Rootless
end LocalStar
