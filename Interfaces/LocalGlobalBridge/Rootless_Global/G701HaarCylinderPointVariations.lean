import Rootless_Global.G700HaarPointCapacity
import TreeAnalysis.DyadicPrecision

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

theorem r184CylinderDensity_eval (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : Word (Child q)) (ha : Word.depth a = n) (f : OmegaCylinderLevelData q n) :
    omegaCylinderLevelPair q n (r165CylinderDensity q n a) f = f ⟨a,ha⟩ := by
  let F := omegaCylinderLevelExtend q n f
  let s := omegaWordLevelCount q n
  have he : omegaCylinderLevelRestrict q n F = f := omegaCylinderLevel_restrict_extend q n f
  have h := omegaCylinderLevelPair_restrict q n (r165WordSpike a s) F
  rw [he] at h
  change omegaCylinderLevelPair q n (r165CylinderDensity q n a) f = omegaCylinderPair q n (r165WordSpike a s) F at h
  rw [h]
  unfold omegaCylinderPair
  have hp : ∀ w, r165WordSpike a s w * F w = r165WordSpike a (s * F a) w := by
    intro w
    by_cases hw : w = a
    · subst w
      rw [r165WordSpike_at _ _ _ rfl,r165WordSpike_at _ _ _ rfl]
    · rw [r165WordSpike_off _ _ _ hw,r165WordSpike_off _ _ _ hw,zero_mul]
  rw [omegaWordLevelSum_congr q n _ _ hp,r165WordSpike_sum q n a (s*F a) ha]
  change inv s * (s * F a) = _
  rw [← mul_assoc,TField.inv_mul_cancel' (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)),one_mul]
  exact congrArg (fun g : OmegaCylinderLevelData q n => g ⟨a,ha⟩) he

theorem r184PointFunctional_eval (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : Word (Child q)) (ha : Word.depth a = n) (f : OmegaCylinderLevelData q n)
    (hf : (omegaCylinderCodePot hq ⟨n,f⟩).fn [] = 𝟘) :
    r184PointFunctional q n hq a (omegaCylinderCodePot hq ⟨n,f⟩) = f ⟨a,ha⟩ := by
  unfold r184PointFunctional
  rw [r184MeanFreePair _ _ hf]
  change omegaHaarWeightedPair (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (r165CylinderDensity q n a)))
    (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n f)) = _
  rw [omegaHaarWordPot_analyze_pair q n hq]
  exact r184CylinderDensity_eval q n hq a ha f

theorem r184PointTest_vanishFrom (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) :
    VanishFrom (r184PointTest q n hq a).fn (TreeN.succ n) := by
  intro w hw
  change inv ((natCast q + -𝟙)*natCast n) * (r182GreenFactor q (Word.depth w) * (r184PointDensity q n hq a).fn w) = 𝟘
  have h : (r184PointDensity q n hq a).fn w = 𝟘 :=
    omegaHaarWordPot_vanishFrom (omegaLevelHaarAnalyze q hq n (r165CylinderDensity q n a)) w hw
  rw [h,mul_zero,mul_zero]

def r184PointCylinder (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) : OmegaCylinderLevelData q n :=
  omegaLevelHaarSynth (omegaHaarRecoverCode (r184PointTest q n hq a) (r184PointTest_balanced q n hq a) n)

theorem r184PointCylinder_exact (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) :
    FinPot.Eqv (omegaCylinderCodePot hq ⟨n,r184PointCylinder q n hq a⟩) (r184PointTest q n hq a) := by
  let u := r184PointTest q n hq a
  let h := r184PointTest_balanced q n hq a
  change FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaLevelHaarSynth (omegaHaarRecoverCode u h n)))) u
  rw [omegaLevelHaarAnalyze_synth]
  intro w
  cases TreeN.le_or_lt (Word.depth w) n with
  | inl hw =>
    exact congrArg (fun f : OmegaCylinderLevelData q (Word.depth w) => f ⟨w,rfl⟩) (omegaHaarRecoverCode_level u h n (Word.depth w) hw)
  | inr hw =>
    rw [omegaHaarWordPot_vanishFrom (omegaHaarRecoverCode u h n) w (TreeN.succ_le_of_lt hw),r184PointTest_vanishFrom q n hq a w (TreeN.succ_le_of_lt hw)]

theorem r184PointCylinder_variational (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (hb : (𝟘 : QStar) < natCast q + -𝟙)
    (hn : TreeN.PathLT TreeN.zero n) (a : Word (Child q)) (ha : Word.depth a = n) :
    let f := r184PointCylinder q n hq a
    (omegaCylinderCodePot hq ⟨n,f⟩).fn [] = 𝟘 ∧ f ⟨a,ha⟩ = 𝟙 ∧
    omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq ⟨n,f⟩) (omegaCylinderCodePot hq ⟨n,f⟩) = inv (natCast n) ∧
    ∀ g : OmegaCylinderLevelData q n, (omegaCylinderCodePot hq ⟨n,g⟩).fn [] = 𝟘 → g ⟨a,ha⟩ = 𝟙 →
      inv (natCast n) ≤ omegaHaarFiniteEnergyPair (omegaCylinderCodePot hq ⟨n,g⟩) (omegaCylinderCodePot hq ⟨n,g⟩) := by
  let f := r184PointCylinder q n hq a
  let u := r184PointTest q n hq a
  have he := r184PointCylinder_exact q n hq a
  have h0 : (omegaCylinderCodePot hq ⟨n,f⟩).fn [] = 𝟘 := (he []).trans (r184PointTest_meanFree q n hq a)
  have hp : r184PointFunctional q n hq a (omegaCylinderCodePot hq ⟨n,f⟩) = r184PointFunctional q n hq a u :=
    omegaHaarWeightedPair_congr (FinPot.Eqv.refl _) he
  refine ⟨h0,?_,?_,?_⟩
  · exact (r184PointFunctional_eval q n hq a ha f h0).symm.trans (hp.trans (r184PointTest_eval q n hq hb hn a ha))
  · exact (omegaHaarFiniteEnergyPair_congr he he).trans (r184PointTest_energy q n hq hb hn a ha)
  · intro g hg hga
    exact r184PointTest_minimal q n hq hb hn a ha _ ((r184PointFunctional_eval q n hq a ha g hg).trans hga)

theorem r184PointCapacity_smallDepth (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ n : TreeN, TreeN.PathLT TreeN.zero n ∧ inv (natCast n) < δ := by
  let n := TreeN.succ (archBound (inv δ))
  have h : inv δ < natCast n := lt_of_le_of_lt (le_archBound (inv δ)) (natCast_lt (TreeN.lt_succ_self _))
  have hi := inv_lt_inv (inv_pos hδ) h
  rw [inv_inv' (ne_zero_of_pos hδ)] at hi
  exact ⟨n,TreeN.zero_lt_succ _,hi⟩

end Rootless
end LocalStar
