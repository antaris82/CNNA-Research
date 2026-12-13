import Rootless_Global.G398LevelHaarForm

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCylinderLevelMean_zero (q n : TreeN) :
    omegaCylinderLevelMean q n (fun _ => 𝟘) = fun _ => 𝟘 := by
  funext w
  change inv (natCast q) * FinSum.sumC q (fun c =>
    omegaCylinderLevelExtend q (TreeN.succ n) (fun _ => 𝟘) (c :: w.val)) = 𝟘
  have he : FinSum.sumC q (fun c =>
      omegaCylinderLevelExtend q (TreeN.succ n) (fun _ => 𝟘) (c :: w.val)) = 𝟘 := by
    apply LocalStar.sumC_eq_zero
    intro c
    unfold omegaCylinderLevelExtend
    split <;> rfl
  rw [he, mul_zero]

def omegaLevelHaarRefine {q n : TreeN} (C : OmegaLevelHaarCode q n) :
    OmegaLevelHaarCode q (TreeN.succ n) :=
  .step C (fun _ => 𝟘) (omegaCylinderLevelMean_zero q n)

theorem omegaLevelHaarSynth_refine {q n : TreeN} (C : OmegaLevelHaarCode q n) :
    omegaLevelHaarSynth (omegaLevelHaarRefine C) = omegaCylinderLevelLift q n (omegaLevelHaarSynth C) := by
  funext w
  change omegaCylinderLevelLift q n (omegaLevelHaarSynth C) w + 𝟘 = _
  rw [add_zero]

theorem omegaLevelHaarAnalyze_lift (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q n) :
    omegaLevelHaarAnalyze q hq (TreeN.succ n) (omegaCylinderLevelLift q n f) =
      omegaLevelHaarRefine (omegaLevelHaarAnalyze q hq n f) := by
  have h := omegaLevelHaarAnalyze_synth q hq (TreeN.succ n)
    (omegaLevelHaarRefine (omegaLevelHaarAnalyze q hq n f))
  rw [omegaLevelHaarSynth_refine, omegaLevelHaarSynth_analyze] at h
  exact h

theorem omegaLevelHaarPair_refine (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : OmegaLevelHaarCode q n) :
    omegaLevelHaarPair (omegaLevelHaarRefine a) (omegaLevelHaarRefine b) = omegaLevelHaarPair a b := by
  rw [← omegaLevelHaarPair_synth q hq (TreeN.succ n), omegaLevelHaarSynth_refine,
    omegaLevelHaarSynth_refine, omegaCylinderLevelLift_isometry q n hq,
    omegaLevelHaarPair_synth q hq n]

def omegaLevelHaarRefineMany {q n : TreeN} : (k : TreeN) → OmegaLevelHaarCode q n →
    OmegaLevelHaarCode q (k+n)
  | [], C => C
  | _ :: k, C => omegaLevelHaarRefine (omegaLevelHaarRefineMany k C)

theorem omegaLevelHaarPair_refineMany (q n k : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : OmegaLevelHaarCode q n) :
    omegaLevelHaarPair (omegaLevelHaarRefineMany k a) (omegaLevelHaarRefineMany k b) =
      omegaLevelHaarPair a b := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change omegaLevelHaarPair (omegaLevelHaarRefine (omegaLevelHaarRefineMany k a))
      (omegaLevelHaarRefine (omegaLevelHaarRefineMany k b)) = _
    rw [omegaLevelHaarPair_refine q (k+n) hq, ih]

theorem omegaLevelHaarPair_commonRefinements (q n k l : TreeN)
    (hq : (𝟘 : QStar) < natCast q) (a b : OmegaLevelHaarCode q n) :
    omegaLevelHaarPair (omegaLevelHaarRefineMany k a) (omegaLevelHaarRefineMany k b) =
      omegaLevelHaarPair (omegaLevelHaarRefineMany l a) (omegaLevelHaarRefineMany l b) := by
  rw [omegaLevelHaarPair_refineMany q n k hq, omegaLevelHaarPair_refineMany q n l hq]

def omegaLevelHaarPairAcross {q n : TreeN} (k : TreeN)
    (a : OmegaLevelHaarCode q n) (b : OmegaLevelHaarCode q (k+n)) : QStar :=
  omegaLevelHaarPair (omegaLevelHaarRefineMany k a) b

theorem omegaLevelHaarPairAcross_refineBoth (q n k l : TreeN)
    (hq : (𝟘 : QStar) < natCast q)
    (a : OmegaLevelHaarCode q n) (b : OmegaLevelHaarCode q (k+n)) :
    omegaLevelHaarPair (omegaLevelHaarRefineMany l (omegaLevelHaarRefineMany k a))
      (omegaLevelHaarRefineMany l b) = omegaLevelHaarPairAcross k a b := by
  exact omegaLevelHaarPair_refineMany q (k+n) l hq _ _

theorem omegaLevelHaarPair_nonneg (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : OmegaLevelHaarCode q n) : 𝟘 ≤ omegaLevelHaarPair a a := by
  rw [← omegaLevelHaarPair_synth q hq n]
  exact omegaCylinderLevelPair_nonneg q n hq _

theorem omegaLevelHaarPair_definite (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : OmegaLevelHaarCode q n)
    (h : omegaLevelHaarPair a a = 𝟘) (h2 : omegaLevelHaarPair b b = 𝟘) : a = b := by
  have ha : omegaLevelHaarSynth a = fun _ => 𝟘 :=
    omegaCylinderLevelPair_definite q n hq _ ((omegaLevelHaarPair_synth q hq n a a).trans h)
  have hb : omegaLevelHaarSynth b = fun _ => 𝟘 :=
    omegaCylinderLevelPair_definite q n hq _ ((omegaLevelHaarPair_synth q hq n b b).trans h2)
  have he := congrArg (omegaLevelHaarAnalyze q hq n) (ha.trans hb.symm)
  rw [omegaLevelHaarAnalyze_synth, omegaLevelHaarAnalyze_synth] at he
  exact he

end Rootless
end LocalStar
