import Phase3_0092.HaarTailCarrier
import Rootless_Global.G435BalancedHaarImage

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem lowAtDepth {q : TreeN} (N : TreeN) (w : Word (Child q))
    (h : TreeN.PathLE (Word.depth w) N) : p3cpLowFactor N (Word.depth w) = 𝟙 := by
  cases w with
  | nil => rfl
  | cons c u =>
    change (if TreeN.PathLE N (Word.depth u) then (𝟘 : QStar) else 𝟙) = 𝟙
    have hh : TreeN.PathLT (Word.depth u) N := TreeN.lt_of_succ_le h
    rw [ite_eq_right (fun hn => TreeN.not_lt_of_le hn hh)]

private theorem lowAboveDepth {q : TreeN} (N : TreeN) (w : Word (Child q))
    (h : TreeN.PathLT N (Word.depth w)) : p3cpLowFactor N (Word.depth w) = 𝟘 := by
  cases w with
  | nil => exact (TreeN.not_lt_zero N h).elim
  | cons c u =>
    change (if TreeN.PathLE N (Word.depth u) then (𝟘 : QStar) else 𝟙) = 𝟘
    rw [ite_eq_left (TreeN.le_of_lt_succ h)]

theorem p3cq_low_recover_code {q : TreeN} (N : TreeN) (p : FinPot q) (hp : OmegaHaarFiniteBalanced p) :
    FinPot.Eqv (p3cpLowPot N p) (omegaHaarWordPot (omegaHaarRecoverCode p hp N)) := by
  intro w
  change p3cpLowFactor N (Word.depth w) * p.fn w = _
  cases TreeN.le_or_lt (Word.depth w) N with
  | inl h =>
    rw [lowAtDepth N w h,one_mul]
    exact (congrArg (fun f : OmegaCylinderLevelData q (Word.depth w) => f ⟨w,rfl⟩)
      (omegaHaarRecoverCode_level p hp N (Word.depth w) h)).symm
  | inr h =>
    rw [lowAboveDepth N w h,zero_mul,omegaHaarWordPot_vanishFrom (omegaHaarRecoverCode p hp N) w (TreeN.succ_le_of_lt h)]

theorem p3cq_low_word_step {q n : TreeN} (C : OmegaLevelHaarCode q n)
    (d : OmegaCylinderLevelData q (TreeN.succ n)) (hd : omegaCylinderLevelMean q n d = fun _ => 𝟘) :
    FinPot.Eqv (p3cpLowPot n (omegaHaarWordPot (.step C d hd))) (omegaHaarWordPot C) := by
  intro w
  change p3cpLowFactor n (Word.depth w) * (omegaHaarWordPot (.step C d hd)).fn w = _
  cases TreeN.le_or_lt (Word.depth w) n with
  | inl h =>
    rw [lowAtDepth n w h,one_mul]
    exact congrArg (fun f : OmegaCylinderLevelData q (Word.depth w) => f ⟨w,rfl⟩)
      (omegaHaarWordPot_level_step_lower C d hd h)
  | inr h =>
    rw [lowAboveDepth n w h,zero_mul,omegaHaarWordPot_vanishFrom C w (TreeN.succ_le_of_lt h)]

theorem p3cq_low_cylinder_mean (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    FinPot.Eqv (p3cpLowPot n (omegaHaarWordPot (omegaLevelHaarAnalyze q hq (TreeN.succ n) f)))
      (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n f))) :=
  p3cq_low_word_step (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n f))
    (omegaCylinderLevelDetail q n f) (omegaCylinderLevelMean_detail_zero q n hq f)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cq_low_recover_code
#print axioms LocalStar.Rootless.p3cq_low_word_step
#print axioms LocalStar.Rootless.p3cq_low_cylinder_mean
