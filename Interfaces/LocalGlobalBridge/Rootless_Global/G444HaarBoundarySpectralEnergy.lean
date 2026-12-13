import Rootless_Global.G443LinearHaarTrace

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaCylinderLevelLift_zero (q n : TreeN) :
    omegaCylinderLevelLift q n (fun _ => 𝟘) = fun _ => 𝟘 :=
  omegaCylinderLevelLift_restrict q n (fun _ => 𝟘)

theorem omegaHaarWordPot_analyze_zero (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (fun _ => 𝟘))) FinPot.zero := by
  let p := omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (fun _ => 𝟘))
  have hp : (omegaHaarWeightedForm q hq).sq p = 𝟘 := by
    change omegaHaarWeightedPair (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (fun _ => 𝟘)))
      (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (fun _ => 𝟘))) = 𝟘
    refine (omegaHaarWordPot_analyze_pair q n hq (fun _ => 𝟘) (fun _ => 𝟘)).trans ?_
    change omegaCylinderLevelPair q n (omegaCylinderLevelRestrict q n (fun _ => 𝟘)) (omegaCylinderLevelRestrict q n (fun _ => 𝟘)) = 𝟘
    rw [omegaCylinderLevelPair_restrict]
    unfold omegaCylinderPair
    rw [omegaWordLevelSum_congr q n _ (fun _ => 𝟘) (fun _ => zero_mul (𝟘 : QStar)),omegaWordLevelSum_const,mul_zero,mul_zero]
  exact omegaHaarWeightedForm_definite q hq p hp

theorem omegaHaarBlockValue_wrong_depth {q : TreeN} (u : Word (Child q)) (A : TreeN → QStar) (w : Word (Child q))
    (h : Word.depth w ≠ TreeN.succ (Word.depth u)) : omegaHaarBlockValue u A w = 𝟘 := by
  cases w with
  | nil => rfl
  | cons c v =>
    unfold omegaHaarBlockValue
    apply ite_eq_right
    intro he
    subst v
    exact h rfl

theorem omegaHaarBlockCodePot_values {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u : Word (Child q)) (A : TreeN → QStar) (hbal : FinSum.sumC q (fun c => A c.idx) = 𝟘) :
    ∀ w, (omegaCylinderCodePot hq (omegaHaarBlockCode u A)).fn w = omegaHaarBlockValue u A w := by
  let n := Word.depth u
  let f := omegaHaarBlockValue u A
  let d := omegaCylinderLevelRestrict q (TreeN.succ n) f
  have hd : omegaCylinderLevelMean q n d = fun _ => 𝟘 := by
    change omegaCylinderLevelMean q n (omegaCylinderLevelRestrict q (TreeN.succ n) f) = _
    rw [omegaCylinderLevelMean_restrict,omegaCylinderMean_balanced_zero q f (omegaHaarBlockValue_mean_zero u A hbal)] <;> rfl
  let Z := omegaLevelHaarAnalyze q hq n (fun _ => 𝟘)
  let C : OmegaLevelHaarCode q (TreeN.succ n) := .step Z d hd
  have hs : omegaLevelHaarSynth C = d := by
    change omegaCylinderLevelSynth q n (omegaLevelHaarSynth Z) d = d
    rw [show omegaLevelHaarSynth Z = (fun _ => 𝟘) from omegaLevelHaarSynth_analyze q hq n _,show omegaCylinderLevelSynth q n (fun _ => 𝟘) d = (fun w => omegaCylinderLevelLift q n (fun _ => 𝟘) w + d w) from rfl,
      omegaCylinderLevelLift_zero q n]
    funext w
    exact zero_add _
  have he : omegaLevelHaarAnalyze q hq (TreeN.succ n) d = C := by
    calc
      _ = omegaLevelHaarAnalyze q hq (TreeN.succ n) (omegaLevelHaarSynth C) := congrArg (omegaLevelHaarAnalyze q hq (TreeN.succ n)) hs.symm
      _ = C := omegaLevelHaarAnalyze_synth q hq (TreeN.succ n) C
  intro w
  change (omegaHaarWordPot (omegaLevelHaarAnalyze q hq (TreeN.succ n) d)).fn w = f w
  rw [he]
  change (omegaHaarWordPot Z).fn w + omegaCylinderLevelExtend q (TreeN.succ n) d w = f w
  rw [show (omegaHaarWordPot Z).fn w = 𝟘 from omegaHaarWordPot_analyze_zero q n hq w,zero_add]
  by_cases h : Word.depth w = TreeN.succ n
  · exact omegaCylinderLevelExtend_restrict_at q _ f w h
  · unfold omegaCylinderLevelExtend
    rw [dite_eq_right h]
    exact (omegaHaarBlockValue_wrong_depth u A w h).symm

theorem omegaHaarBlockValue_product_zero {q : TreeN} (u v : Word (Child q)) (A B : TreeN → QStar)
    (h : u ≠ v) (w : Word (Child q)) : omegaHaarBlockValue u A w * omegaHaarBlockValue v B w = 𝟘 := by
  cases w with
  | nil => exact zero_mul _
  | cons c t =>
    change (if t = u then A c.idx else 𝟘) * (if t = v then B c.idx else 𝟘) = 𝟘
    by_cases he : t = u
    · subst t
      rw [ite_eq_right h,mul_zero]
    · rw [ite_eq_right he,zero_mul]

theorem omegaHaarBlockCode_pair_distinct {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u v : Word (Child q)) (A B : TreeN → QStar) (hne : u ≠ v)
    (ha : FinSum.sumC q (fun c => A c.idx) = 𝟘) (hb : FinSum.sumC q (fun c => B c.idx) = 𝟘) :
    omegaFiniteCylinderPair (omegaHaarBlockCode u A) (omegaHaarBlockCode v B) = 𝟘 := by
  rw [← omegaCylinderCodePot_pair hq]
  apply omegaHaarWeightedPair_zero_of_product
  intro w
  rw [omegaHaarBlockCodePot_values hq u A ha w,omegaHaarBlockCodePot_values hq v B hb w]
  exact omegaHaarBlockValue_product_zero u v A B hne w

theorem omegaHaarBlockEmbedded_orthogonal {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (u v : Word (Child q)) (A B : TreeN → QStar) (hne : u ≠ v)
    (ha : FinSum.sumC q (fun c => A c.idx) = 𝟘) (hb : FinSum.sumC q (fun c => B c.idx) = 𝟘) :
    cpair (omegaFiniteCylinderEmbed q hq (Quot.mk _ (omegaHaarBlockCode u A)))
      (omegaFiniteCylinderEmbed q hq (Quot.mk _ (omegaHaarBlockCode v B))) = TreeR.ofQ (𝟘 : QStar) := by
  refine (omegaFiniteCylinderEmbed_pair q hq (Quot.mk _ (omegaHaarBlockCode u A))
    (Quot.mk _ (omegaHaarBlockCode v B))).trans ?_
  change TreeR.ofQ (omegaFiniteCylinderPair (omegaHaarBlockCode u A) (omegaHaarBlockCode v B)) = _
  rw [omegaHaarBlockCode_pair_distinct hq u v A B hne ha hb]

def omegaHaarEnergyRate (q n : TreeN) : QStar :=
  (natCast q + -𝟙) * omegaWordLevelCount q n

theorem omegaHaarEnergyRate_weight (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    omegaHaarEnergyRate q n * omegaSectorCylinderWeight q (TreeN.succ n) = 𝟙 + -inv (natCast q) := by
  let c := omegaWordLevelCount q n
  have hc : c ≠ 𝟘 := ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)
  have hqn : (natCast q : QStar) ≠ 𝟘 := ne_zero_of_pos hq
  change ((natCast q + -𝟙)*c)*inv (natCast q*c) = _
  rw [inv_mul_distrib hqn hc,mul_mul_mul_comm (natCast q + -𝟙) c (inv (natCast q)) (inv c),LocalStar.mul_inv_self hc,mul_one,
    right_distrib,LocalStar.mul_inv_self hqn,neg_mul,one_mul]

theorem omegaHaarBlock_energy_rate (b : TreeN) (hq : (𝟘 : QStar) < natCast (TreeN.succ b))
    (u : Word (Child (TreeN.succ b))) (A : TreeN → QStar) :
    omegaHaarEnergyRate (TreeN.succ b) (Word.depth u) * omegaFiniteCylinderPair (omegaHaarBlockCode u A) (omegaHaarBlockCode u A) =
      omegaBalancedAmplitudeNorm b A * (𝟙 + -inv (omegaNoteArity b)) := by
  rw [omegaHaarBlockCode_pair_same hq u A A,← mul_assoc,omegaHaarEnergyRate_weight _ _ hq]
  exact mul_comm _ _

theorem omegaShiftedHaarMode_exact_energy_boundary_rate (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A)
      (omegaHaarEnergyRate (TreeN.succ (TreeN.succ b)) (Word.depth u) * omegaFiniteCylinderPair (omegaHaarBlockCode u A) (omegaHaarBlockCode u A)) := by
  rw [omegaHaarBlock_energy_rate (TreeN.succ b) (natCast_pos (TreeN.zero_lt_succ _)) u A]
  exact omegaShiftedHaarMode_exact_rational_energy b _ A z label hl

theorem omegaShiftedHaarMode_energy_trace_rate (b : TreeN) (root : OmegaNode TreeN.zero)
    (u : Word (Child (TreeN.succ (TreeN.succ b)))) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (E : QStar) (hE : OmegaExactPrimitiveEnergy TreeN.zero (omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A) E)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    TreeR.ofQ E = TreeR.ofQ (omegaHaarEnergyRate (TreeN.succ (TreeN.succ b)) (Word.depth u)) *
      cnorm2 (omegaPotentialCylinderTrace b TreeN.zero root (omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u) A)
        E hE.1 (omegaEnergyBound_nonneg _ _ _ hE.1) hp) := by
  rw [omegaShiftedHaarMode_trace_norm b root u A E hE.1 (omegaEnergyBound_nonneg _ _ _ hE.1) hp,← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  have he := omegaExactPrimitiveEnergy_unique TreeN.zero _ E _ hE (omegaShiftedHaarMode_exact_energy_boundary_rate b root u A z label hl)
  rw [he,omegaHaarBlockCode_pair_same (natCast_pos (TreeN.zero_lt_succ _)) u A A] <;> rfl

end Rootless
end LocalStar
