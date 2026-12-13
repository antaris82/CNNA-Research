import Rootless_Global.G383RecursiveCylinderHaar

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaCylinderBalanced (q : TreeN) (d : Word (Child q) → QStar) : Prop :=
  ∀ w, FinSum.sumC q (fun c => d (c :: w)) = 𝟘

def omegaCylinderSynth {q : TreeN} (a d : Word (Child q) → QStar) :
    Word (Child q) → QStar :=
  fun w => omegaCylinderLiftOne a w + d w

theorem omegaCylinderMean_add (q : TreeN) (f g : Word (Child q) → QStar) :
    omegaCylinderMean q (fun w => f w + g w) =
      (fun w => omegaCylinderMean q f w + omegaCylinderMean q g w) := by
  funext w
  unfold omegaCylinderMean
  rw [FinSum.sumC_add, left_distrib]

theorem omegaCylinderMean_balanced_zero (q : TreeN)
    (d : Word (Child q) → QStar) (hd : OmegaCylinderBalanced q d) :
    omegaCylinderMean q d = (fun _ => 𝟘) := by
  funext w
  unfold omegaCylinderMean
  rw [hd w, mul_zero]

theorem omegaCylinderSynth_analysis_mean (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a d : Word (Child q) → QStar) (hd : OmegaCylinderBalanced q d) :
    omegaCylinderMean q (omegaCylinderSynth a d) = a := by
  unfold omegaCylinderSynth
  rw [omegaCylinderMean_add, omegaCylinderMean_liftOne q hq a,
    omegaCylinderMean_balanced_zero q d hd]
  funext w
  exact add_zero _

theorem omegaCylinderSynth_analysis_detail (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a d : Word (Child q) → QStar) (hd : OmegaCylinderBalanced q d) :
    omegaCylinderDetail q (omegaCylinderSynth a d) = d := by
  unfold omegaCylinderDetail
  rw [omegaCylinderSynth_analysis_mean q hq a d hd]
  funext w
  change (omegaCylinderLiftOne a w + d w) + -omegaCylinderLiftOne a w = d w
  rw [add_comm (omegaCylinderLiftOne a w), add_assoc, add_neg_cancel, add_zero]

theorem omegaCylinderAnalysis_detail_balanced (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) : OmegaCylinderBalanced q (omegaCylinderDetail q f) :=
  omegaCylinderDetail_balanced q hq f

theorem omegaCylinderSynth_analysis (q : TreeN) (f : Word (Child q) → QStar) :
    omegaCylinderSynth (omegaCylinderMean q f) (omegaCylinderDetail q f) = f :=
  (omegaCylinderHaar_reconstruct q f).symm

inductive OmegaCylinderHaarCode (q : TreeN) : TreeN → Type where
  | base (a : Word (Child q) → QStar) : OmegaCylinderHaarCode q TreeN.zero
  | step {n : TreeN} (rest : OmegaCylinderHaarCode q n)
      (d : Word (Child q) → QStar) (balanced : OmegaCylinderBalanced q d) :
      OmegaCylinderHaarCode q (TreeN.succ n)

def omegaCylinderHaarCodeSynth {q : TreeN} :
    {n : TreeN} → OmegaCylinderHaarCode q n → Word (Child q) → QStar
  | _, .base a => a
  | _, .step rest d _ => omegaCylinderSynth (omegaCylinderHaarCodeSynth rest) d

def omegaCylinderHaarCodeAnalyze (q : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    (n : TreeN) → (Word (Child q) → QStar) → OmegaCylinderHaarCode q n
  | [], f => .base f
  | _ :: n, f => .step (omegaCylinderHaarCodeAnalyze q hq n (omegaCylinderMean q f))
      (omegaCylinderDetail q f) (omegaCylinderAnalysis_detail_balanced q hq f)

theorem omegaCylinderHaarCodeSynth_analyze (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (n : TreeN) (f : Word (Child q) → QStar) :
    omegaCylinderHaarCodeSynth (omegaCylinderHaarCodeAnalyze q hq n f) = f := by
  induction n generalizing f with
  | nil => rfl
  | cons c n ih =>
    cases c
    change omegaCylinderSynth
      (omegaCylinderHaarCodeSynth (omegaCylinderHaarCodeAnalyze q hq n (omegaCylinderMean q f)))
      (omegaCylinderDetail q f) = f
    rw [ih, omegaCylinderSynth_analysis]

theorem omegaCylinderHaarCodeAnalyze_synth (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (n : TreeN) (C : OmegaCylinderHaarCode q n) :
    omegaCylinderHaarCodeAnalyze q hq n (omegaCylinderHaarCodeSynth C) = C := by
  induction C with
  | base a => rfl
  | @step n rest d hd ih =>
    change OmegaCylinderHaarCode.step
      (omegaCylinderHaarCodeAnalyze q hq n
        (omegaCylinderMean q (omegaCylinderSynth (omegaCylinderHaarCodeSynth rest) d)))
      (omegaCylinderDetail q (omegaCylinderSynth (omegaCylinderHaarCodeSynth rest) d)) _ = _
    simp only [omegaCylinderSynth_analysis_mean q hq _ d hd,
      omegaCylinderSynth_analysis_detail q hq _ d hd, ih]

end Rootless
end LocalStar
