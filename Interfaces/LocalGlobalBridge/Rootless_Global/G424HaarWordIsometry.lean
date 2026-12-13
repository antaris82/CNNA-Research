import Rootless_Global.G423WeightedHaarFiniteForm

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def omegaCylinderLevelPot (q n : TreeN) (f : OmegaCylinderLevelData q n) : FinPot q where
  fn := omegaCylinderLevelExtend q n f
  supp := omegaSectorWords q n
  vanish := by
    intro w hw
    unfold omegaCylinderLevelExtend
    apply dite_eq_right
    intro hd
    apply hw
    have h := omegaSectorWords_complete q w
    rw [hd] at h
    exact h

theorem omegaCylinderLevelPot_vanishFrom (q n : TreeN) (f : OmegaCylinderLevelData q n) :
    VanishFrom (omegaCylinderLevelPot q n f).fn (TreeN.succ n) := by
  intro w hw
  change omegaCylinderLevelExtend q n f w = 𝟘
  unfold omegaCylinderLevelExtend
  apply dite_eq_right
  intro hd
  rw [hd] at hw
  exact TreeN.not_lt_of_le (TreeN.le_refl n) (TreeN.lt_of_succ_le hw)

theorem omegaCylinderLevelPot_pair (q n : TreeN) (f g : OmegaCylinderLevelData q n) :
    omegaHaarWeightedPair (omegaCylinderLevelPot q n f) (omegaCylinderLevelPot q n g) = omegaCylinderLevelPair q n f g := by
  rw [omegaHaarWeightedPair_on _ _ (omegaCylinderLevelPot_vanishFrom q n f)]
  let h := fun w : Word (Child q) => (omegaSectorCylinderWeight q (Word.depth w) * omegaCylinderLevelExtend q n f w) * omegaCylinderLevelExtend q n g w
  change sumL (Tfull q n).verts h = _
  have hs : sumL (omegaSectorWords q n) h = sumL (Tfull q n).verts h := by
    apply sumL_sub_carrier (omegaSectorWords_nodup q n) (Tfull q n).nodup
    · intro w hw
      apply (Tfull_mem n w).mpr
      rw [omegaSectorWords_depth q n w hw]
      exact TreeN.le_refl n
    · intro w _ hw
      have hz := (omegaCylinderLevelPot q n f).vanish w hw
      change omegaCylinderLevelExtend q n f w = 𝟘 at hz
      dsimp only [h]
      rw [hz,mul_zero,zero_mul]
  rw [← hs]
  have he : sumL (omegaSectorWords q n) h = sumL (omegaSectorWords q n) (fun w => omegaSectorCylinderWeight q n * (omegaCylinderLevelExtend q n f w * omegaCylinderLevelExtend q n g w)) := by
    apply sumL_congr
    intro w hw
    dsimp only [h]
    rw [omegaSectorWords_depth q n w hw,mul_assoc]
  rw [he,sumL_mul_left,omegaSectorWords_sum] <;> rfl

theorem omegaCylinderLevelPot_cross_zero (q n : TreeN) (u : FinPot q)
    (hu : VanishFrom u.fn (TreeN.succ n)) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaHaarWeightedPair u (omegaCylinderLevelPot q (TreeN.succ n) f) = 𝟘 := by
  apply omegaHaarWeightedPair_zero_of_product
  intro w
  by_cases hd : Word.depth w = TreeN.succ n
  · rw [hu w (by rw [hd]; exact TreeN.le_refl _),zero_mul]
  · change u.fn w * omegaCylinderLevelExtend q (TreeN.succ n) f w = 𝟘
    unfold omegaCylinderLevelExtend
    rw [dite_eq_right hd,mul_zero]

def omegaHaarWordPot {q : TreeN} : {n : TreeN} → OmegaLevelHaarCode q n → FinPot q
  | _, .base a => omegaCylinderLevelPot q TreeN.zero a
  | _, .step rest d _ => (omegaHaarWordPot rest).add (omegaCylinderLevelPot q _ d)

theorem omegaHaarWordPot_vanishFrom {q n : TreeN} (C : OmegaLevelHaarCode q n) :
    VanishFrom (omegaHaarWordPot C).fn (TreeN.succ n) := by
  induction C with
  | base a => exact omegaCylinderLevelPot_vanishFrom q TreeN.zero a
  | @step n C d hd ih =>
    change VanishFrom ((omegaHaarWordPot C).add (omegaCylinderLevelPot q (TreeN.succ n) d)).fn (TreeN.succ (TreeN.succ n))
    exact vanishFrom_add (vanishFrom_mono ih (TreeN.le_of_lt (TreeN.lt_succ_self _))) (omegaCylinderLevelPot_vanishFrom q _ d)

theorem omegaHaarWordPot_pair {q n : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaLevelHaarCode q n) :
    omegaHaarWeightedPair (omegaHaarWordPot C) (omegaHaarWordPot D) = omegaLevelHaarPair C D := by
  induction C with
  | base a =>
    cases D with
    | base b => exact omegaCylinderLevelPot_pair q TreeN.zero a b
  | @step n C d hd ih =>
    cases D with
    | step D e he =>
      let a := omegaHaarWordPot C
      let b := omegaHaarWordPot D
      let x := omegaCylinderLevelPot q (TreeN.succ n) d
      let y := omegaCylinderLevelPot q (TreeN.succ n) e
      let Q := omegaHaarWeightedForm q hq
      change Q.form (a.add x) (b.add y) = omegaLevelHaarPair C D + omegaCylinderLevelPair q (TreeN.succ n) d e
      rw [Q.add_left, Q.add_right a b y, Q.add_right x b y]
      have h1 : Q.form a y = 𝟘 := omegaCylinderLevelPot_cross_zero q n a (omegaHaarWordPot_vanishFrom C) e
      have h2 : Q.form x b = 𝟘 := (Q.comm x b).trans (omegaCylinderLevelPot_cross_zero q n b (omegaHaarWordPot_vanishFrom D) d)
      have h3 : Q.form a b = omegaLevelHaarPair C D := ih D
      have h4 : Q.form x y = omegaCylinderLevelPair q (TreeN.succ n) d e := omegaCylinderLevelPot_pair q _ d e
      rw [h1,h2,h3,h4,add_zero,zero_add]

theorem omegaHaarWordPot_refine {q n : TreeN} (C : OmegaLevelHaarCode q n) :
    FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarRefine C)) (omegaHaarWordPot C) := by
  intro w
  change (omegaHaarWordPot C).fn w + omegaCylinderLevelExtend q (TreeN.succ n) (fun _ => 𝟘) w = _
  unfold omegaCylinderLevelExtend
  split <;> exact add_zero _

theorem omegaHaarWordPot_refineMany {q n : TreeN} (C : OmegaLevelHaarCode q n) (k : TreeN) :
    FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarRefineMany k C)) (omegaHaarWordPot C) := by
  induction k with
  | nil => exact FinPot.Eqv.refl _
  | cons c k ih =>
    cases c
    exact FinPot.Eqv.trans (omegaHaarWordPot_refine (omegaLevelHaarRefineMany k C)) ih

theorem omegaHaarWordPot_analyze_pair (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : OmegaCylinderLevelData q n) :
    omegaHaarWeightedPair (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n f)) (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n g)) = omegaCylinderLevelPair q n f g := by
  rw [omegaHaarWordPot_pair hq, ← omegaLevelHaarPair_synth q hq n, omegaLevelHaarSynth_analyze, omegaLevelHaarSynth_analyze]

end Rootless
end LocalStar
