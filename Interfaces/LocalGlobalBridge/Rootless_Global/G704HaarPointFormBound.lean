import Rootless_Global.G701HaarCylinderPointVariations

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

theorem r184WordCount_ge_one (q n : TreeN) (hq : (𝟙 : QStar) ≤ natCast q) :
    (𝟙 : QStar) ≤ omegaWordLevelCount q n := by
  induction n with
  | nil => exact le_refl _
  | cons c n ih =>
    cases c
    change (𝟙 : QStar) ≤ natCast q * omegaWordLevelCount q n
    have h := mul_le_mul_of_nonneg_left (le_trans zero_le_one hq) ih
    rw [mul_one] at h
    exact le_trans hq h

theorem r184Rate_ge_one (q n : TreeN) (hq : (𝟙 : QStar) ≤ natCast q) (hb : (𝟙 : QStar) ≤ natCast q + -𝟙) :
    (𝟙 : QStar) ≤ omegaHaarEnergyRate q n := by
  unfold omegaHaarEnergyRate
  have h := mul_le_mul_of_nonneg_left (le_trans zero_le_one hb) (r184WordCount_ge_one q n hq)
  rw [mul_one] at h
  exact le_trans hb h

theorem r184MeanFree_norm_le_energy {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (hq1 : (𝟙 : QStar) ≤ natCast q) (hb1 : (𝟙 : QStar) ≤ natCast q + -𝟙) (f : FinPot q) (hf : f.fn [] = 𝟘) :
    omegaHaarWeightedPair f f ≤ omegaHaarFiniteEnergyPair f f := by
  unfold omegaHaarFiniteEnergyPair
  have hs : VanishFrom (omegaHaarSpectralPot f).fn (TreeN.succ f.dep) := by
    intro w hw
    change omegaHaarWordRate q w * f.fn w = 𝟘
    rw [f.vanishFrom w hw,mul_zero]
  rw [omegaHaarWeightedPair_on f f f.vanishFrom,omegaHaarWeightedPair_on (omegaHaarSpectralPot f) f hs]
  apply sumL_le
  intro w _
  cases w with
  | nil =>
    change (omegaSectorCylinderWeight q TreeN.zero * f.fn []) * f.fn [] ≤
      (omegaSectorCylinderWeight q TreeN.zero * (𝟘 * f.fn [])) * f.fn []
    simp only [hf,mul_zero] <;> exact le_refl _
  | cons c w =>
    let z := f.fn (c::w)
    let d := omegaHaarEnergyRate q (Word.depth w)
    let W := omegaSectorCylinderWeight q (Word.depth (c::w))
    change (W*z)*z ≤ (W*(d*z))*z
    rw [mul_assoc W z z,mul_assoc W (d*z) z,mul_assoc d z z]
    apply mul_le_mul_of_nonneg_left (omegaSectorCylinderWeight_nonneg q hq _)
    have h := mul_le_mul_of_nonneg_right (mul_self_nonneg z) (r184Rate_ge_one q (Word.depth w) hq1 hb1)
    rw [one_mul] at h
    exact h

theorem r184PointTest_form_bound (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hq1 : (𝟙 : QStar) ≤ natCast q) (hb1 : (𝟙 : QStar) ≤ natCast q + -𝟙)
    (hn : TreeN.PathLT TreeN.zero n) (a : Word (Child q)) (ha : Word.depth a = n) :
    let u := r184PointTest q n hq a
    omegaHaarWeightedPair u u + omegaHaarFiniteEnergyPair u u ≤ inv (natCast n) + inv (natCast n) := by
  let u := r184PointTest q n hq a
  have he : omegaHaarFiniteEnergyPair u u = inv (natCast n) :=
    r184PointTest_energy q n hq (lt_of_lt_of_le zero_lt_one hb1) hn a ha
  have h := r184MeanFree_norm_le_energy hq hq1 hb1 u (r184PointTest_meanFree q n hq a)
  rw [he] at h
  change omegaHaarWeightedPair u u + omegaHaarFiniteEnergyPair u u ≤ _
  rw [he]
  exact add_le_add_right _ h

end Rootless
end LocalStar
