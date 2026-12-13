import Rootless_Global.G600HaarCylinderEnergyRecursion
import Rootless_Global.G452HaarLevelMultiplier

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy PolyId

def r182MultiplierPair {q : TreeN} (s : TreeN → QStar) (f g : FinPot q) : QStar :=
  omegaHaarWeightedPair (omegaHaarLevelMultiplier s f) g

theorem r182MultiplierLevelPot (s : TreeN → QStar) (q n : TreeN) (f : OmegaCylinderLevelData q n) :
    FinPot.Eqv (omegaHaarLevelMultiplier s (omegaCylinderLevelPot q n f))
      ((omegaCylinderLevelPot q n f).smul (s n)) := by
  intro w
  change s (Word.depth w) * omegaCylinderLevelExtend q n f w = s n * omegaCylinderLevelExtend q n f w
  by_cases hd : Word.depth w = n
  · rw [hd]
  · unfold omegaCylinderLevelExtend
    rw [dite_eq_right hd,mul_zero,mul_zero]

theorem r182MultiplierLevelPair (s : TreeN → QStar) (q n : TreeN) (f g : OmegaCylinderLevelData q n) :
    r182MultiplierPair s (omegaCylinderLevelPot q n f) (omegaCylinderLevelPot q n g) =
      s n * omegaCylinderLevelPair q n f g := by
  unfold r182MultiplierPair
  rw [omegaHaarWeightedPair_congr (r182MultiplierLevelPot s q n f) (FinPot.Eqv.refl _),
    omegaHaarWeightedPair_smul_left,omegaCylinderLevelPot_pair]

theorem r182Multiplier_vanishFrom {q n : TreeN} (s : TreeN → QStar) (u : FinPot q) (h : VanishFrom u.fn n) :
    VanishFrom (omegaHaarLevelMultiplier s u).fn n := by
  intro w hw
  change s (Word.depth w) * u.fn w = 𝟘
  rw [h w hw,mul_zero]

theorem r182MultiplierPair_comm {q : TreeN} (s : TreeN → QStar) (u v : FinPot q) :
    r182MultiplierPair s u v = r182MultiplierPair s v u := by
  unfold r182MultiplierPair
  rw [omegaHaarLevelMultiplier_symmetric,omegaHaarWeightedPair_comm u _]

theorem r182MultiplierPair_add_left {q : TreeN} (s : TreeN → QStar) (u v w : FinPot q) :
    r182MultiplierPair s (u.add v) w = r182MultiplierPair s u w + r182MultiplierPair s v w := by
  unfold r182MultiplierPair
  rw [omegaHaarWeightedPair_congr (omegaHaarLevelMultiplier_add s u v) (FinPot.Eqv.refl _),omegaHaarWeightedPair_add_left]

theorem r182MultiplierPair_add_right {q : TreeN} (s : TreeN → QStar) (u v w : FinPot q) :
    r182MultiplierPair s u (v.add w) = r182MultiplierPair s u v + r182MultiplierPair s u w := by
  rw [r182MultiplierPair_comm s u _,r182MultiplierPair_add_left,r182MultiplierPair_comm s v u,r182MultiplierPair_comm s w u]

theorem r182Multiplier_cross_zero (s : TreeN → QStar) (q n : TreeN) (u : FinPot q)
    (hu : VanishFrom u.fn (TreeN.succ n)) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    r182MultiplierPair s u (omegaCylinderLevelPot q (TreeN.succ n) f) = 𝟘 :=
  omegaCylinderLevelPot_cross_zero q n (omegaHaarLevelMultiplier s u) (r182Multiplier_vanishFrom s u hu) f

theorem r182MultiplierWord_step {q n : TreeN} (s : TreeN → QStar) (C D : OmegaLevelHaarCode q n)
    (f g : OmegaCylinderLevelData q (TreeN.succ n))
    (hf : omegaCylinderLevelMean q n f = fun _ => 𝟘) (hg : omegaCylinderLevelMean q n g = fun _ => 𝟘) :
    r182MultiplierPair s (omegaHaarWordPot (.step C f hf)) (omegaHaarWordPot (.step D g hg)) =
      r182MultiplierPair s (omegaHaarWordPot C) (omegaHaarWordPot D) +
      s (TreeN.succ n) * omegaCylinderLevelPair q (TreeN.succ n) f g := by
  let a := omegaHaarWordPot C
  let b := omegaHaarWordPot D
  let x := omegaCylinderLevelPot q (TreeN.succ n) f
  let y := omegaCylinderLevelPot q (TreeN.succ n) g
  change r182MultiplierPair s (a.add x) (b.add y) = _
  rw [r182MultiplierPair_add_left,r182MultiplierPair_add_right s a b y,r182MultiplierPair_add_right s x b y]
  have h1 : r182MultiplierPair s a y = 𝟘 := r182Multiplier_cross_zero s q n a (omegaHaarWordPot_vanishFrom C) g
  have h2 : r182MultiplierPair s x b = 𝟘 := (r182MultiplierPair_comm s x b).trans
    (r182Multiplier_cross_zero s q n b (omegaHaarWordPot_vanishFrom D) f)
  rw [h1,h2,add_zero,zero_add]
  exact congrArg (fun t => r182MultiplierPair s a b + t) (r182MultiplierLevelPair s q (TreeN.succ n) f g)

def r182MultiplierCylinderPair (s : TreeN → QStar) (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN)
    (f g : OmegaCylinderLevelData q n) : QStar :=
  r182MultiplierPair s (omegaCylinderCodePot hq ⟨n,f⟩) (omegaCylinderCodePot hq ⟨n,g⟩)

theorem r182MultiplierCylinderPair_base (s : TreeN → QStar) (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : OmegaCylinderLevelData q TreeN.zero) :
    r182MultiplierCylinderPair s q hq TreeN.zero f g = s TreeN.zero * omegaCylinderLevelPair q TreeN.zero f g :=
  r182MultiplierLevelPair s q TreeN.zero f g

theorem r182MultiplierCylinderPair_step (s : TreeN → QStar) (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : OmegaCylinderLevelData q (TreeN.succ n)) :
    r182MultiplierCylinderPair s q hq (TreeN.succ n) f g =
      r182MultiplierCylinderPair s q hq n (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n g) +
      s (TreeN.succ n) * omegaCylinderLevelPair q (TreeN.succ n)
        (omegaCylinderLevelDetail q n f) (omegaCylinderLevelDetail q n g) :=
  r182MultiplierWord_step s (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n f))
    (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n g)) _ _
    (omegaCylinderLevelMean_detail_zero q n hq f) (omegaCylinderLevelMean_detail_zero q n hq g)

end Rootless
end LocalStar
