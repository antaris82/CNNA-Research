import Rootless_Global.G597HaarBoundaryHierarchicalKernel

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

theorem r165SpectralLevelPot (q n : TreeN) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    FinPot.Eqv (omegaHaarSpectralPot (omegaCylinderLevelPot q (TreeN.succ n) f))
      ((omegaCylinderLevelPot q (TreeN.succ n) f).smul (omegaHaarEnergyRate q n)) := by
  intro w
  change omegaHaarWordRate q w * omegaCylinderLevelExtend q (TreeN.succ n) f w =
    omegaHaarEnergyRate q n * omegaCylinderLevelExtend q (TreeN.succ n) f w
  by_cases hd : Word.depth w = TreeN.succ n
  · cases w with
    | nil => cases hd
    | cons c u =>
      have h : Word.depth u = n := congrArg (fun t : TreeN => match t with | [] => [] | _ :: s => s) hd
      change omegaHaarEnergyRate q (Word.depth u) * _ = _
      rw [h]
  · unfold omegaCylinderLevelExtend
    rw [dite_eq_right hd,mul_zero,mul_zero]

theorem r165SpectralBasePot (q : TreeN) (f : OmegaCylinderLevelData q TreeN.zero) :
    FinPot.Eqv (omegaHaarSpectralPot (omegaCylinderLevelPot q TreeN.zero f)) FinPot.zero := by
  intro w
  change omegaHaarWordRate q w * omegaCylinderLevelExtend q TreeN.zero f w = 𝟘
  cases w with
  | nil => exact zero_mul _
  | cons c u =>
    unfold omegaCylinderLevelExtend
    rw [dite_eq_right (show Word.depth (c :: u) ≠ TreeN.zero from TreeN.succ_ne_zero (Word.depth u)),mul_zero]

theorem r165LevelEnergyPair (q n : TreeN) (f g : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaHaarFiniteEnergyPair (omegaCylinderLevelPot q (TreeN.succ n) f)
      (omegaCylinderLevelPot q (TreeN.succ n) g) =
      omegaHaarEnergyRate q n * omegaCylinderLevelPair q (TreeN.succ n) f g := by
  unfold omegaHaarFiniteEnergyPair
  rw [omegaHaarWeightedPair_congr (r165SpectralLevelPot q n f) (FinPot.Eqv.refl _),
    omegaHaarWeightedPair_smul_left,omegaCylinderLevelPot_pair]

theorem r165SpectralPot_vanishFrom {q n : TreeN} (u : FinPot q) (h : VanishFrom u.fn n) :
    VanishFrom (omegaHaarSpectralPot u).fn n := by
  intro w hw
  change omegaHaarWordRate q w * u.fn w = 𝟘
  rw [h w hw,mul_zero]

theorem r165EnergyPair_cross_zero (q n : TreeN) (u : FinPot q)
    (hu : VanishFrom u.fn (TreeN.succ n)) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaHaarFiniteEnergyPair u (omegaCylinderLevelPot q (TreeN.succ n) f) = 𝟘 :=
  omegaCylinderLevelPot_cross_zero q n (omegaHaarSpectralPot u) (r165SpectralPot_vanishFrom u hu) f

theorem r165HaarWordEnergy_step {q n : TreeN} (C D : OmegaLevelHaarCode q n)
    (f g : OmegaCylinderLevelData q (TreeN.succ n))
    (hf : omegaCylinderLevelMean q n f = fun _ => 𝟘) (hg : omegaCylinderLevelMean q n g = fun _ => 𝟘) :
    omegaHaarFiniteEnergyPair (omegaHaarWordPot (.step C f hf)) (omegaHaarWordPot (.step D g hg)) =
      omegaHaarFiniteEnergyPair (omegaHaarWordPot C) (omegaHaarWordPot D) +
      omegaHaarEnergyRate q n * omegaCylinderLevelPair q (TreeN.succ n) f g := by
  let a := omegaHaarWordPot C
  let b := omegaHaarWordPot D
  let x := omegaCylinderLevelPot q (TreeN.succ n) f
  let y := omegaCylinderLevelPot q (TreeN.succ n) g
  change omegaHaarFiniteEnergyPair (a.add x) (b.add y) = _
  rw [omegaHaarFiniteEnergyPair_add_left,omegaHaarFiniteEnergyPair_add_right a b y,
    omegaHaarFiniteEnergyPair_add_right x b y]
  have h1 : omegaHaarFiniteEnergyPair a y = 𝟘 := r165EnergyPair_cross_zero q n a (omegaHaarWordPot_vanishFrom C) g
  have h2 : omegaHaarFiniteEnergyPair x b = 𝟘 := (omegaHaarFiniteEnergyPair_comm x b).trans
    (r165EnergyPair_cross_zero q n b (omegaHaarWordPot_vanishFrom D) f)
  rw [h1,h2,add_zero,zero_add]
  exact congrArg (fun t => omegaHaarFiniteEnergyPair a b + t) (r165LevelEnergyPair q n f g)

def r165CylinderEnergy (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN)
    (f g : OmegaCylinderLevelData q n) : QStar :=
  omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq ⟨n,f⟩) (omegaCylinderCodePot hq ⟨n,g⟩)

theorem r165CylinderEnergy_base (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : OmegaCylinderLevelData q TreeN.zero) : r165CylinderEnergy q hq TreeN.zero f g = 𝟘 := by
  change omegaHaarWeightedPair (omegaHaarSpectralPot (omegaCylinderLevelPot q TreeN.zero f))
    (omegaCylinderLevelPot q TreeN.zero g) = 𝟘
  rw [omegaHaarWeightedPair_congr (r165SpectralBasePot q f) (FinPot.Eqv.refl _)]
  apply omegaHaarWeightedPair_zero_of_product
  intro w
  exact zero_mul _

theorem r165CylinderEnergy_step (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : OmegaCylinderLevelData q (TreeN.succ n)) :
    r165CylinderEnergy q hq (TreeN.succ n) f g =
      r165CylinderEnergy q hq n (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n g) +
      omegaHaarEnergyRate q n * omegaCylinderLevelPair q (TreeN.succ n)
        (omegaCylinderLevelDetail q n f) (omegaCylinderLevelDetail q n g) :=
  r165HaarWordEnergy_step (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n f))
    (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n g)) _ _
    (omegaCylinderLevelMean_detail_zero q n hq f) (omegaCylinderLevelMean_detail_zero q n hq g)

end Rootless
end LocalStar
