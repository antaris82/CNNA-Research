import Rootless_Global.G696HaarCriticalGreenResistance
import Rootless_Global.G455HaarFormDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

theorem r184MeanFreePair {q : TreeN} (p u : FinPot q) (hu : u.fn [] = 𝟘) :
    omegaHaarWeightedPair (r181MeanFreePot p) u = omegaHaarWeightedPair p u := by
  rw [omegaHaarWeightedPair_comm (r181MeanFreePot p) u,omegaHaarWeightedPair_comm p u,
    omegaHaarWeightedPair_on u (r181MeanFreePot p) u.vanishFrom,omegaHaarWeightedPair_on u p u.vanishFrom]
  apply sumL_congr
  intro w _
  cases w with
  | nil => simp only [hu,mul_zero,zero_mul]
  | cons c w => rfl

theorem r184Green_nil {q : TreeN} (p : FinPot q) : (r182ScaledGreenPot p).fn [] = 𝟘 := zero_mul _

def r184PointDensity (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) : FinPot q :=
  omegaCylinderCodePot hq ⟨n,r165CylinderDensity q n a⟩

def r184PointFunctional (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) (f : FinPot q) : QStar :=
  omegaHaarWeightedPair (r181MeanFreePot (r184PointDensity q n hq a)) f

def r184PointGreen (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) : FinPot q :=
  r182ScaledGreenPot (r184PointDensity q n hq a)

theorem r184PointGreen_riesz (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) (f : FinPot q) :
    omegaHaarFiniteEnergyPair (r184PointGreen q n hq a) f = (natCast q + -𝟙) * r184PointFunctional q n hq a f := by
  unfold omegaHaarFiniteEnergyPair r184PointGreen r184PointFunctional
  rw [omegaHaarWeightedPair_congr (r182ScaledGreen_inverse hq (r184PointDensity q n hq a)) (FinPot.Eqv.refl f),
    omegaHaarWeightedPair_smul_left]

theorem r184PointGreen_eval (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) (ha : Word.depth a = n) :
    r184PointFunctional q n hq a (r184PointGreen q n hq a) = (natCast q + -𝟙) * natCast n := by
  unfold r184PointFunctional r184PointGreen
  rw [r184MeanFreePair _ _ (r184Green_nil _),omegaHaarWeightedPair_comm]
  change r182GreenDensity q hq n a a = _
  exact r182GreenDensity_diag q n hq a ha

theorem r184PointFunctional_scale (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) (f : FinPot q) (s : QStar) :
    r184PointFunctional q n hq a (f.smul s) = s * r184PointFunctional q n hq a f := by
  unfold r184PointFunctional
  rw [omegaHaarWeightedPair_comm _ (f.smul s),omegaHaarWeightedPair_smul_left,omegaHaarWeightedPair_comm f _]

def r184PointTest (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) : FinPot q :=
  (r184PointGreen q n hq a).smul (inv ((natCast q + -𝟙) * natCast n))

theorem r184PointTest_eval (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (hb : (𝟘 : QStar) < natCast q + -𝟙)
    (hn : TreeN.PathLT TreeN.zero n) (a : Word (Child q)) (ha : Word.depth a = n) :
    r184PointFunctional q n hq a (r184PointTest q n hq a) = 𝟙 := by
  unfold r184PointTest
  rw [r184PointFunctional_scale,r184PointGreen_eval q n hq a ha]
  exact TField.inv_mul_cancel' (ne_zero_of_pos (mul_pos hb (natCast_pos hn)))

theorem r184PointTest_pair (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (hb : (𝟘 : QStar) < natCast q + -𝟙)
    (hn : TreeN.PathLT TreeN.zero n) (a : Word (Child q)) (f : FinPot q) :
    omegaHaarFiniteEnergyPair (r184PointTest q n hq a) f = inv (natCast n) * r184PointFunctional q n hq a f := by
  unfold r184PointTest
  rw [omegaHaarFiniteEnergyPair_smul_left,r184PointGreen_riesz,
    inv_mul_distrib (ne_zero_of_pos hb) (ne_zero_of_pos (natCast_pos hn))]
  let b : QStar := natCast q + -𝟙
  let t : QStar := inv (natCast n)
  change (inv b * t) * (b * r184PointFunctional q n hq a f) = _
  rw [mul_comm (inv b) t,mul_assoc (t : QStar) (inv b),← mul_assoc (inv b) b,
    TField.inv_mul_cancel' (ne_zero_of_pos hb),one_mul]

theorem r184PointTest_energy (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (hb : (𝟘 : QStar) < natCast q + -𝟙)
    (hn : TreeN.PathLT TreeN.zero n) (a : Word (Child q)) (ha : Word.depth a = n) :
    omegaHaarFiniteEnergyPair (r184PointTest q n hq a) (r184PointTest q n hq a) = inv (natCast n) := by
  rw [r184PointTest_pair q n hq hb hn,r184PointTest_eval q n hq hb hn a ha,mul_one]

theorem r184PointTest_meanFree (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) :
    (r184PointTest q n hq a).fn [] = 𝟘 := by
  change inv ((natCast q + -𝟙)*natCast n) * (r184PointGreen q n hq a).fn [] = 𝟘
  rw [show (r184PointGreen q n hq a).fn [] = 𝟘 from r184Green_nil _,mul_zero]

theorem r184PointTest_balanced (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) :
    OmegaHaarFiniteBalanced (r184PointTest q n hq a) := by
  apply omegaHaarFiniteBalanced_congr (u := omegaHaarLevelMultiplier (fun _ => inv ((natCast q + -𝟙)*natCast n)) (r184PointGreen q n hq a))
  · intro w; rfl
  · apply omegaHaarLevelMultiplier_balanced
    apply omegaHaarLevelMultiplier_balanced
    exact omegaHaarWordPot_balanced (omegaLevelHaarAnalyze q hq n (r165CylinderDensity q n a))

theorem r184PointTest_minimal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (hb : (𝟘 : QStar) < natCast q + -𝟙)
    (hn : TreeN.PathLT TreeN.zero n) (a : Word (Child q)) (ha : Word.depth a = n) (f : FinPot q)
    (hf : r184PointFunctional q n hq a f = 𝟙) : inv (natCast n) ≤ omegaHaarFiniteEnergyPair f f := by
  let g := r184PointTest q n hq a
  have he : omegaHaarFiniteEnergyPair g f = inv (natCast n) := by
    rw [show g = r184PointTest q n hq a from rfl,r184PointTest_pair q n hq hb hn a f,hf,mul_one]
  have hg : omegaHaarFiniteEnergyPair g g = inv (natCast n) := r184PointTest_energy q n hq hb hn a ha
  have h := omegaHaarFiniteEnergyPair_nonneg hq (le_of_lt hb) (f.add g.neg)
  rw [omegaHaarFiniteEnergyPair_add_left f g.neg (f.add g.neg),omegaHaarFiniteEnergyPair_add_right f f g.neg,
    omegaHaarFiniteEnergyPair_neg_left g (f.add g.neg),omegaHaarFiniteEnergyPair_add_right g f g.neg,
    omegaHaarFiniteEnergyPair_comm f g.neg,omegaHaarFiniteEnergyPair_neg_left g f,
    omegaHaarFiniteEnergyPair_comm g g.neg,omegaHaarFiniteEnergyPair_neg_left g g,he,hg,add_neg_cancel,neg_zero,add_zero] at h
  exact le_of_sub_nonneg h

end Rootless
end LocalStar
