import Rootless_Global.G462HaarProjectedOperatorBudget
import Rootless_Global.G358CylinderEnergyIncrement

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def omegaBinaryHaarSeriesValue (a : TreeN → QStar) : Word (Child (TreeN.succ TreeN.one)) → QStar
  | [] => 𝟘
  | c::u => if c.idx = TreeN.zero then a (Word.depth u) else -a (Word.depth u)

theorem omegaBinaryHaarSeriesValue_square (a : TreeN → QStar) (c : Child (TreeN.succ TreeN.one))
    (u : Word (Child (TreeN.succ TreeN.one))) :
    omegaBinaryHaarSeriesValue a (c::u) * omegaBinaryHaarSeriesValue a (c::u) =
      a (Word.depth u) * a (Word.depth u) := by
  change (if c.idx = TreeN.zero then a (Word.depth u) else -a (Word.depth u)) *
    (if c.idx = TreeN.zero then a (Word.depth u) else -a (Word.depth u)) = _
  by_cases h : c.idx = TreeN.zero
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,neg_mul_neg]

theorem omegaBinaryHaarSeriesValue_sum (a : TreeN → QStar) (u : Word (Child (TreeN.succ TreeN.one))) :
    FinSum.sumC (TreeN.succ TreeN.one) (fun c => omegaBinaryHaarSeriesValue a (c::u)) = 𝟘 := by
  change FinSum.sumC (UnitChild.only :: UnitChild.only :: [])
    (fun c => omegaBinaryHaarSeriesValue a (c::u)) = 𝟘
  rw [FinSum.sumC_cons,FinSum.sumC_cons,FinSum.sumC_nil]
  change 𝟘 + a (Word.depth u) + -a (Word.depth u) = 𝟘
  rw [zero_add,add_neg_cancel]

def omegaBinaryHaarSeriesDetail (a : TreeN → QStar) (n : TreeN) :
    OmegaCylinderLevelData (TreeN.succ TreeN.one) (TreeN.succ n) :=
  omegaCylinderLevelRestrict _ _ (omegaBinaryHaarSeriesValue a)

theorem omegaBinaryHaarSeriesDetail_balanced (a : TreeN → QStar) (n : TreeN) :
    omegaCylinderLevelMean (TreeN.succ TreeN.one) n (omegaBinaryHaarSeriesDetail a n) = fun _ => 𝟘 := by
  funext u
  refine (congrFun (omegaCylinderLevelMean_restrict (TreeN.succ TreeN.one) n (omegaBinaryHaarSeriesValue a)) u).trans ?_
  change omegaCylinderMean (TreeN.succ TreeN.one) (omegaBinaryHaarSeriesValue a) u.val = 𝟘
  unfold omegaCylinderMean
  rw [omegaBinaryHaarSeriesValue_sum,mul_zero]

def omegaBinaryHaarSeriesCode (a : TreeN → QStar) : (n : TreeN) → OmegaLevelHaarCode (TreeN.succ TreeN.one) n
  | [] => .base (fun _ => 𝟘)
  | _::n => .step (omegaBinaryHaarSeriesCode a n) (omegaBinaryHaarSeriesDetail a n) (omegaBinaryHaarSeriesDetail_balanced a n)

def omegaBinaryHaarSeriesPot (a : TreeN → QStar) (n : TreeN) : FinPot (TreeN.succ TreeN.one) :=
  omegaHaarWordPot (omegaBinaryHaarSeriesCode a n)

def omegaBinaryHaarSeriesLayer (a : TreeN → QStar) (n : TreeN) : FinPot (TreeN.succ TreeN.one) :=
  omegaCylinderLevelPot _ _ (omegaBinaryHaarSeriesDetail a n)

theorem omegaBinaryHaarSeriesPot_balanced (a : TreeN → QStar) (n : TreeN) :
    OmegaHaarFiniteBalanced (omegaBinaryHaarSeriesPot a n) := omegaHaarWordPot_balanced _

theorem omegaBinaryHaarSeriesPot_vanish (a : TreeN → QStar) (n : TreeN) :
    VanishFrom (omegaBinaryHaarSeriesPot a n).fn (TreeN.succ n) := omegaHaarWordPot_vanishFrom _

theorem omegaBinaryHaarSeriesPot_step (a : TreeN → QStar) (n : TreeN) :
    omegaBinaryHaarSeriesPot a (TreeN.succ n) = (omegaBinaryHaarSeriesPot a n).add (omegaBinaryHaarSeriesLayer a n) := rfl

theorem omegaBinaryHaarSeriesPot_zero (a : TreeN → QStar) :
    FinPot.Eqv (omegaBinaryHaarSeriesPot a TreeN.zero) FinPot.zero := by
  intro w
  change omegaCylinderLevelExtend (TreeN.succ TreeN.one) TreeN.zero (fun _ => 𝟘) w = 𝟘
  unfold omegaCylinderLevelExtend
  by_cases h : Word.depth w = TreeN.zero
  · rw [dite_eq_left h]
  · rw [dite_eq_right h]

theorem omegaBinaryHaarSeriesPot_value_below (a : TreeN → QStar) (n : TreeN)
    (w : Word (Child (TreeN.succ TreeN.one))) (h : TreeN.PathLE (Word.depth w) n) :
    (omegaBinaryHaarSeriesPot a n).fn w = omegaBinaryHaarSeriesValue a w := by
  induction n with
  | nil =>
    cases w with
    | nil => rfl
    | cons c w => exact (TreeN.not_lt_of_le h (TreeN.zero_lt_succ _)).elim
  | cons c n ih =>
    cases c
    change TreeN.PathLE (Word.depth w) (TreeN.succ n) at h
    cases TreeN.eq_or_lt_of_le h with
    | inl he =>
      have hh := congrFun (omegaHaarWordPot_level_step_top (omegaBinaryHaarSeriesCode a n)
        (omegaBinaryHaarSeriesDetail a n) (omegaBinaryHaarSeriesDetail_balanced a n)) ⟨w,he⟩
      exact hh
    | inr hl =>
      have hm := TreeN.le_of_lt_succ hl
      have hh := congrFun (omegaHaarWordPot_level_step_lower (omegaBinaryHaarSeriesCode a n)
        (omegaBinaryHaarSeriesDetail a n) (omegaBinaryHaarSeriesDetail_balanced a n) hm) ⟨w,rfl⟩
      exact hh.trans (ih hm)

theorem omegaBinaryHaarSeriesPot_cut (a : TreeN → QStar) (H n : TreeN) (h : TreeN.PathLE H n) :
    FinPot.Eqv (omegaHaarLevelMultiplier (omegaHaarDepthCutFactor H) (omegaBinaryHaarSeriesPot a n))
      (omegaBinaryHaarSeriesPot a H) := by
  intro w
  change omegaHaarDepthCutFactor H (Word.depth w) * (omegaBinaryHaarSeriesPot a n).fn w =
    (omegaBinaryHaarSeriesPot a H).fn w
  unfold omegaHaarDepthCutFactor
  by_cases hw : TreeN.PathLE (Word.depth w) H
  · rw [ite_eq_left hw,one_mul,omegaBinaryHaarSeriesPot_value_below a n w (TreeN.le_trans hw h),
      omegaBinaryHaarSeriesPot_value_below a H w hw]
  · rw [ite_eq_right hw,zero_mul]
    cases TreeN.le_or_lt (Word.depth w) H with
    | inl hm => exact (hw hm).elim
    | inr hm => exact (omegaBinaryHaarSeriesPot_vanish a H w (TreeN.succ_le_of_lt hm)).symm

theorem omegaBinaryHaarSeriesLayer_norm (a : TreeN → QStar) (n : TreeN) :
    omegaHaarWeightedPair (omegaBinaryHaarSeriesLayer a n) (omegaBinaryHaarSeriesLayer a n) = a n * a n := by
  let q := TreeN.succ TreeN.one
  let d := omegaBinaryHaarSeriesDetail a n
  change omegaHaarWeightedPair (omegaCylinderLevelPot q (TreeN.succ n) d) (omegaCylinderLevelPot q (TreeN.succ n) d) = _
  rw [omegaCylinderLevelPot_pair]
  change omegaCylinderPair q (TreeN.succ n) (omegaCylinderLevelExtend q (TreeN.succ n) d)
    (omegaCylinderLevelExtend q (TreeN.succ n) d) = _
  rw [omegaCylinderPair_eq_of_level q (TreeN.succ n) (omegaCylinderLevelExtend q (TreeN.succ n) d)
    (omegaCylinderLevelExtend q (TreeN.succ n) d) (omegaBinaryHaarSeriesValue a) (omegaBinaryHaarSeriesValue a)
    (omegaCylinderLevelExtend_restrict_at q (TreeN.succ n) _) (omegaCylinderLevelExtend_restrict_at q (TreeN.succ n) _)]
  unfold omegaCylinderPair
  have he : omegaWordLevelSum q (TreeN.succ n) (fun w => omegaBinaryHaarSeriesValue a w * omegaBinaryHaarSeriesValue a w) =
    omegaWordLevelSum q (TreeN.succ n) (fun _ => a n * a n) := by
    rw [← omegaSectorWords_sum,← omegaSectorWords_sum]
    apply sumL_congr
    intro w hw
    have hd := omegaSectorWords_depth q (TreeN.succ n) w hw
    cases w with
    | nil => cases hd
    | cons c u =>
      change TreeN.succ (Word.depth u) = TreeN.succ n at hd
      rw [omegaBinaryHaarSeriesValue_square a c u,TreeN.succ_injective hd]
  rw [he,omegaWordLevelSum_const]
  unfold omegaSectorCylinderWeight
  rw [← mul_assoc,LocalStar.inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q _ (natCast_pos (TreeN.zero_lt_succ _)))),one_mul]

theorem omegaBinaryHaarSeriesLayer_spectral (a : TreeN → QStar) (n : TreeN) :
    FinPot.Eqv (omegaHaarSpectralPot (omegaBinaryHaarSeriesLayer a n))
      ((omegaBinaryHaarSeriesLayer a n).smul (omegaHaarEnergyRate (TreeN.succ TreeN.one) n)) := by
  intro w
  change omegaHaarWordRate (TreeN.succ TreeN.one) w * (omegaBinaryHaarSeriesLayer a n).fn w =
    omegaHaarEnergyRate (TreeN.succ TreeN.one) n * (omegaBinaryHaarSeriesLayer a n).fn w
  by_cases h : Word.depth w = TreeN.succ n
  · rw [← omegaHaarDepthRate_word, h] <;> rfl
  · have hz : (omegaBinaryHaarSeriesLayer a n).fn w = 𝟘 := by
      change omegaCylinderLevelExtend _ (TreeN.succ n) (omegaBinaryHaarSeriesDetail a n) w = 𝟘
      unfold omegaCylinderLevelExtend
      rw [dite_eq_right h]
    rw [hz,mul_zero,mul_zero]

theorem omegaBinaryHaarSeriesLayer_form (hq : (𝟘 : QStar) < natCast (TreeN.succ TreeN.one))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ TreeN.one) + -𝟙) (a : TreeN → QStar) (n : TreeN) :
    (omegaHaarFormNorm _ hq hp).sq (omegaBinaryHaarSeriesLayer a n) =
      a n * a n + omegaHaarEnergyRate (TreeN.succ TreeN.one) n * (a n * a n) := by
  change omegaHaarWeightedPair (omegaBinaryHaarSeriesLayer a n) (omegaBinaryHaarSeriesLayer a n) +
    omegaHaarWeightedPair (omegaHaarSpectralPot (omegaBinaryHaarSeriesLayer a n)) (omegaBinaryHaarSeriesLayer a n) = _
  rw [omegaHaarWeightedPair_congr (omegaBinaryHaarSeriesLayer_spectral a n) (FinPot.Eqv.refl _),
    omegaHaarWeightedPair_smul_left,omegaBinaryHaarSeriesLayer_norm]

end Rootless
end LocalStar
