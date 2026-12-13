import Rootless_Global.G392FiniteCylinderLevels

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCylinderLevelPair_restrict (q n : TreeN) (f g : Word (Child q) → QStar) :
    omegaCylinderLevelPair q n (omegaCylinderLevelRestrict q n f) (omegaCylinderLevelRestrict q n g) =
      omegaCylinderPair q n f g := by
  unfold omegaCylinderLevelPair
  exact omegaCylinderPair_eq_of_level q n _ _ _ _
    (omegaCylinderLevelExtend_restrict_at q n f) (omegaCylinderLevelExtend_restrict_at q n g)

theorem omegaCylinderLevelMean_restrict (q n : TreeN) (f : Word (Child q) → QStar) :
    omegaCylinderLevelMean q n (omegaCylinderLevelRestrict q (TreeN.succ n) f) =
      omegaCylinderLevelRestrict q n (omegaCylinderMean q f) := by
  funext w
  change omegaCylinderMean q (omegaCylinderLevelExtend q (TreeN.succ n)
    (omegaCylinderLevelRestrict q (TreeN.succ n) f)) w.val = omegaCylinderMean q f w.val
  unfold omegaCylinderMean
  apply congrArg (fun x : QStar => inv (natCast q) * x)
  apply FinSum.sumC_congr
  intro c
  apply omegaCylinderLevelExtend_restrict_at
  change TreeN.succ (Word.depth w.val) = TreeN.succ n
  rw [w.property]

theorem omegaCylinderLevelLift_restrict (q n : TreeN) (f : Word (Child q) → QStar) :
    omegaCylinderLevelLift q n (omegaCylinderLevelRestrict q n f) =
      omegaCylinderLevelRestrict q (TreeN.succ n) (omegaCylinderLiftOne f) := by
  funext w
  obtain ⟨w,hw⟩ := w
  cases w with
  | nil => cases hw
  | cons c w =>
    change omegaCylinderLevelExtend q n (omegaCylinderLevelRestrict q n f) w = f w
    apply omegaCylinderLevelExtend_restrict_at
    change TreeN.succ (Word.depth w) = TreeN.succ n at hw
    exact congrArg (fun x : TreeN => match x with | [] => [] | _ :: t => t) hw

def omegaCylinderLevelDetail (q n : TreeN) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    OmegaCylinderLevelData q (TreeN.succ n) :=
  fun w => f w + -omegaCylinderLevelLift q n (omegaCylinderLevelMean q n f) w

theorem omegaCylinderLevelDetail_restrict (q n : TreeN) (f : Word (Child q) → QStar) :
    omegaCylinderLevelDetail q n (omegaCylinderLevelRestrict q (TreeN.succ n) f) =
      omegaCylinderLevelRestrict q (TreeN.succ n) (omegaCylinderDetail q f) := by
  unfold omegaCylinderLevelDetail
  rw [omegaCylinderLevelMean_restrict, omegaCylinderLevelLift_restrict] <;> rfl

theorem omegaCylinderLevelHaar_pair_split (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaCylinderLevelPair q (TreeN.succ n) f g =
      omegaCylinderLevelPair q n (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n g) +
      omegaCylinderLevelPair q (TreeN.succ n) (omegaCylinderLevelDetail q n f) (omegaCylinderLevelDetail q n g) := by
  let F := omegaCylinderLevelExtend q (TreeN.succ n) f
  let G := omegaCylinderLevelExtend q (TreeN.succ n) g
  have hf : omegaCylinderLevelRestrict q (TreeN.succ n) F = f := omegaCylinderLevel_restrict_extend q _ f
  have hg : omegaCylinderLevelRestrict q (TreeN.succ n) G = g := omegaCylinderLevel_restrict_extend q _ g
  have h := omegaCylinderPair_haar_split q n hq F G
  rw [← omegaCylinderLevelPair_restrict q (TreeN.succ n) F G,
    ← omegaCylinderLevelPair_restrict q n (omegaCylinderMean q F) (omegaCylinderMean q G),
    ← omegaCylinderLevelPair_restrict q (TreeN.succ n) (omegaCylinderDetail q F) (omegaCylinderDetail q G),
    ← omegaCylinderLevelMean_restrict, ← omegaCylinderLevelMean_restrict,
    ← omegaCylinderLevelDetail_restrict, ← omegaCylinderLevelDetail_restrict, hf, hg] at h
  exact h

theorem omegaCylinderLevelDetail_orthogonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q (TreeN.succ n)) (g : OmegaCylinderLevelData q n) :
    omegaCylinderLevelPair q (TreeN.succ n) (omegaCylinderLevelLift q n g) (omegaCylinderLevelDetail q n f) = 𝟘 := by
  let F := omegaCylinderLevelExtend q (TreeN.succ n) f
  let G := omegaCylinderLevelExtend q n g
  have hf : omegaCylinderLevelRestrict q (TreeN.succ n) F = f := omegaCylinderLevel_restrict_extend q _ f
  have hg : omegaCylinderLevelRestrict q n G = g := omegaCylinderLevel_restrict_extend q _ g
  have h := omegaCylinderDetail_orthogonal q n hq F G
  rw [← omegaCylinderLevelPair_restrict, ← omegaCylinderLevelLift_restrict, ← omegaCylinderLevelDetail_restrict, hf, hg] at h
  exact h

theorem omegaCylinderLevelMean_contraction (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaCylinderLevelPair q n (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n f) ≤
      omegaCylinderLevelPair q (TreeN.succ n) f f := by
  rw [omegaCylinderLevelHaar_pair_split q n hq f f]
  exact le_add_of_nonneg_right (omegaCylinderLevelPair_nonneg q (TreeN.succ n) hq (omegaCylinderLevelDetail q n f))

theorem omegaCylinderLevelLift_injective (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : OmegaCylinderLevelData q n) (h : omegaCylinderLevelLift q n f = omegaCylinderLevelLift q n g) : f = g := by
  have he := congrArg (omegaCylinderLevelMean q n) h
  rw [omegaCylinderLevelMean_lift q n hq, omegaCylinderLevelMean_lift q n hq] at he
  exact he

theorem omegaCylinderLevelHaar_reconstruct (q n : TreeN) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    (fun w => omegaCylinderLevelLift q n (omegaCylinderLevelMean q n f) w + omegaCylinderLevelDetail q n f w) = f := by
  funext w
  unfold omegaCylinderLevelDetail
  rw [add_comm (omegaCylinderLevelLift q n (omegaCylinderLevelMean q n f) w), LocalStar.sub_add_cancel']

theorem omegaCylinderLevelMean_add (q n : TreeN)
    (f g : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaCylinderLevelMean q n (fun w => f w + g w) =
      fun w => omegaCylinderLevelMean q n f w + omegaCylinderLevelMean q n g w := by
  unfold omegaCylinderLevelMean
  rw [omegaCylinderLevelExtend_add, omegaCylinderMean_add]
  funext w
  rfl

theorem omegaCylinderLevelMean_detail_zero (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaCylinderLevelMean q n (omegaCylinderLevelDetail q n f) = fun _ => 𝟘 := by
  let F := omegaCylinderLevelExtend q (TreeN.succ n) f
  have hf : omegaCylinderLevelRestrict q (TreeN.succ n) F = f := omegaCylinderLevel_restrict_extend q _ f
  rw [← hf, omegaCylinderLevelDetail_restrict, omegaCylinderLevelMean_restrict,
    omegaCylinderMean_balanced_zero q (omegaCylinderDetail q F) (omegaCylinderDetail_balanced q hq F)]
  funext w
  rfl

def omegaCylinderLevelSynth (q n : TreeN) (a : OmegaCylinderLevelData q n)
    (d : OmegaCylinderLevelData q (TreeN.succ n)) : OmegaCylinderLevelData q (TreeN.succ n) :=
  fun w => omegaCylinderLevelLift q n a w + d w

theorem omegaCylinderLevelSynth_mean (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : OmegaCylinderLevelData q n) (d : OmegaCylinderLevelData q (TreeN.succ n))
    (hd : omegaCylinderLevelMean q n d = fun _ => 𝟘) :
    omegaCylinderLevelMean q n (omegaCylinderLevelSynth q n a d) = a := by
  unfold omegaCylinderLevelSynth
  rw [omegaCylinderLevelMean_add, omegaCylinderLevelMean_lift q n hq, hd]
  funext w
  exact add_zero _

theorem omegaCylinderLevelSynth_detail (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : OmegaCylinderLevelData q n) (d : OmegaCylinderLevelData q (TreeN.succ n))
    (hd : omegaCylinderLevelMean q n d = fun _ => 𝟘) :
    omegaCylinderLevelDetail q n (omegaCylinderLevelSynth q n a d) = d := by
  unfold omegaCylinderLevelDetail
  rw [omegaCylinderLevelSynth_mean q n hq a d hd]
  funext w
  change (omegaCylinderLevelLift q n a w + d w) + -omegaCylinderLevelLift q n a w = d w
  rw [add_comm (omegaCylinderLevelLift q n a w), add_assoc, add_neg_cancel, add_zero]

inductive OmegaLevelHaarCode (q : TreeN) : TreeN → Type where
  | base (a : OmegaCylinderLevelData q TreeN.zero) : OmegaLevelHaarCode q TreeN.zero
  | step {n : TreeN} (rest : OmegaLevelHaarCode q n) (d : OmegaCylinderLevelData q (TreeN.succ n))
      (balanced : omegaCylinderLevelMean q n d = fun _ => 𝟘) : OmegaLevelHaarCode q (TreeN.succ n)

def omegaLevelHaarAnalyze (q : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    (n : TreeN) → OmegaCylinderLevelData q n → OmegaLevelHaarCode q n
  | [], f => .base f
  | _ :: n, f => .step (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n f))
      (omegaCylinderLevelDetail q n f) (omegaCylinderLevelMean_detail_zero q n hq f)

def omegaLevelHaarSynth {q : TreeN} : {n : TreeN} → OmegaLevelHaarCode q n → OmegaCylinderLevelData q n
  | _, .base a => a
  | _, .step rest d _ => omegaCylinderLevelSynth q _ (omegaLevelHaarSynth rest) d

theorem omegaLevelHaarSynth_analyze (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (n : TreeN) (f : OmegaCylinderLevelData q n) :
    omegaLevelHaarSynth (omegaLevelHaarAnalyze q hq n f) = f := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change omegaCylinderLevelSynth q n (omegaLevelHaarSynth (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n f)))
      (omegaCylinderLevelDetail q n f) = f
    rw [ih]
    exact omegaCylinderLevelHaar_reconstruct q n f

theorem omegaLevelHaarAnalyze_synth (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (n : TreeN) (C : OmegaLevelHaarCode q n) :
    omegaLevelHaarAnalyze q hq n (omegaLevelHaarSynth C) = C := by
  induction C with
  | base a => rfl
  | @step n rest d hd ih =>
    change OmegaLevelHaarCode.step
      (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n (omegaCylinderLevelSynth q n (omegaLevelHaarSynth rest) d)))
      (omegaCylinderLevelDetail q n (omegaCylinderLevelSynth q n (omegaLevelHaarSynth rest) d)) _ = _
    simp only [omegaCylinderLevelSynth_mean q n hq _ d hd,
      omegaCylinderLevelSynth_detail q n hq _ d hd, ih]

def omegaLevelHaarPair {q : TreeN} : {n : TreeN} → OmegaLevelHaarCode q n → OmegaLevelHaarCode q n → QStar
  | _, .base a, .base b => omegaCylinderLevelPair q TreeN.zero a b
  | _, .step a d _, .step b e _ =>
      omegaLevelHaarPair a b + omegaCylinderLevelPair q _ d e

theorem omegaLevelHaarPair_synth (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN)
    (a b : OmegaLevelHaarCode q n) :
    omegaCylinderLevelPair q n (omegaLevelHaarSynth a) (omegaLevelHaarSynth b) = omegaLevelHaarPair a b := by
  induction a with
  | base a =>
    cases b with
    | base b => rfl
  | @step n a d hd ih =>
    cases b with
    | step b e he =>
      change omegaCylinderLevelPair q (TreeN.succ n) (omegaCylinderLevelSynth q n (omegaLevelHaarSynth a) d)
        (omegaCylinderLevelSynth q n (omegaLevelHaarSynth b) e) = _
      rw [omegaCylinderLevelHaar_pair_split q n hq,
        omegaCylinderLevelSynth_mean q n hq _ d hd, omegaCylinderLevelSynth_mean q n hq _ e he,
        omegaCylinderLevelSynth_detail q n hq _ d hd, omegaCylinderLevelSynth_detail q n hq _ e he, ih]
      rfl

end Rootless
end LocalStar
