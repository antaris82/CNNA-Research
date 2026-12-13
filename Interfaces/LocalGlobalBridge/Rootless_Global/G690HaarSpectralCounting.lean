import Rootless_Global.G683HaarPBRateComparison

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy PolyId

def r181HaarMultiplicity (b n : TreeN) : QStar :=
  omegaWordLevelSum (TreeN.succ b) n (fun _ => FinSum.sumC b (fun _ => 𝟙))

theorem r181Arity_difference (b : TreeN) : (natCast (TreeN.succ b) : QStar) + -𝟙 = natCast b := by
  change (𝟙 + natCast b) + -(𝟙 : QStar) = natCast b
  rw [add_comm (𝟙 : QStar),add_sub_cancel_right]

theorem r181HaarMultiplicity_rate (b n : TreeN) :
    r181HaarMultiplicity b n = omegaHaarEnergyRate (TreeN.succ b) n := by
  unfold r181HaarMultiplicity omegaHaarEnergyRate
  rw [LocalStar.sumC_const,mul_one,omegaWordLevelSum_const,r181Arity_difference,mul_comm (omegaWordLevelCount (TreeN.succ b) n)]

def r181HaarCumulativeCount (b : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => r181HaarCumulativeCount b n + r181HaarMultiplicity b n

theorem r181HaarCumulativeCount_closed (b N : TreeN) :
    r181HaarCumulativeCount b N = omegaWordLevelCount (TreeN.succ b) N + -𝟙 := by
  induction N with
  | nil => change (𝟘 : QStar) = 𝟙 + -𝟙; rw [add_neg_cancel]
  | cons c n ih =>
    change r181HaarCumulativeCount b n + r181HaarMultiplicity b n =
      natCast (TreeN.succ b)*omegaWordLevelCount (TreeN.succ b) n + -𝟙
    rw [ih,r181HaarMultiplicity_rate]
    unfold omegaHaarEnergyRate
    exact polyCheck_sound (lookup [natCast (TreeN.succ b),omegaWordLevelCount (TreeN.succ b) n]) r181LevelSum_closed_cert

theorem r181HaarRate_pos (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    (𝟘 : QStar) < omegaHaarEnergyRate (TreeN.succ b) n := by
  unfold omegaHaarEnergyRate
  rw [r181Arity_difference]
  exact mul_pos (natCast_pos hb) (omegaCylinderLevelCount_pos _ _ (natCast_pos (TreeN.zero_lt_succ _)))

def r181ZetaOnePartial (b : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => r181ZetaOnePartial b n + r181HaarMultiplicity b n * inv (omegaHaarEnergyRate (TreeN.succ b) n)

theorem r181ZetaOnePartial_count (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    r181ZetaOnePartial b N = natCast N := by
  induction N with
  | nil => rfl
  | cons c n ih =>
    change r181ZetaOnePartial b n + r181HaarMultiplicity b n * inv (omegaHaarEnergyRate (TreeN.succ b) n) = 𝟙 + natCast n
    rw [ih,r181HaarMultiplicity_rate,TField.mul_inv_cancel' (ne_zero_of_pos (r181HaarRate_pos b n hb)),add_comm]

def r181ZetaTwoPartial (b : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => r181ZetaTwoPartial b n + r181HaarMultiplicity b n *
      (inv (omegaHaarEnergyRate (TreeN.succ b) n) * inv (omegaHaarEnergyRate (TreeN.succ b) n))

def r181WeightSum (q : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::n => r181WeightSum q n + omegaSectorCylinderWeight q n

theorem r181ZetaTwoPartial_scaled (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    natCast b * r181ZetaTwoPartial b N = r181WeightSum (TreeN.succ b) N := by
  induction N with
  | nil => exact mul_zero _
  | cons c n ih =>
    change natCast b * (r181ZetaTwoPartial b n + r181HaarMultiplicity b n *
      (inv (omegaHaarEnergyRate (TreeN.succ b) n) * inv (omegaHaarEnergyRate (TreeN.succ b) n))) =
      r181WeightSum (TreeN.succ b) n + omegaSectorCylinderWeight (TreeN.succ b) n
    rw [left_distrib,ih,r181HaarMultiplicity_rate,← mul_assoc (omegaHaarEnergyRate (TreeN.succ b) n),
      TField.mul_inv_cancel' (ne_zero_of_pos (r181HaarRate_pos b n hb)),one_mul]
    unfold omegaHaarEnergyRate omegaSectorCylinderWeight
    rw [r181Arity_difference,inv_mul_distrib (ne_zero_of_pos (natCast_pos hb))
      (ne_zero_of_pos (omegaCylinderLevelCount_pos _ _ (natCast_pos (TreeN.zero_lt_succ _)))),
      ← mul_assoc,TField.mul_inv_cancel' (ne_zero_of_pos (natCast_pos hb)),one_mul]

theorem r181WeightSum_step_cert :
    polyCheck (PE.var TreeN.zero*(PE.one + -PE.var TreeN.one) +
      (PE.var TreeN.zero + -PE.one)*PE.var TreeN.one)
      (PE.var TreeN.zero + -PE.var TreeN.one) = true := by decide +kernel

theorem r181WeightSum_closed (q N : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    (natCast q + -𝟙)*r181WeightSum q N = natCast q * (𝟙 + -omegaSectorCylinderWeight q N) := by
  induction N with
  | nil =>
    change (natCast q + -𝟙)*(𝟘 : QStar) = natCast q*(𝟙 + -inv 𝟙)
    rw [mul_zero,inv_one,add_neg_cancel,mul_zero]
  | cons c n ih =>
    cases c
    change (natCast q + -𝟙)*(r181WeightSum q n+omegaSectorCylinderWeight q n) =
      natCast q*(𝟙 + -omegaSectorCylinderWeight q (TreeN.succ n))
    rw [left_distrib,ih]
    calc
      _ = natCast q + -omegaSectorCylinderWeight q n :=
        polyCheck_sound (lookup [natCast q,omegaSectorCylinderWeight q n]) r181WeightSum_step_cert
      _ = _ := by rw [left_distrib,mul_one,mul_neg,omegaSectorCylinderWeight_step q hq]

theorem r181ZetaTwoPartial_closed (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    natCast b * (natCast b * r181ZetaTwoPartial b N) =
      natCast (TreeN.succ b)*(𝟙 + -omegaSectorCylinderWeight (TreeN.succ b) N) := by
  rw [r181ZetaTwoPartial_scaled b N hb,← r181Arity_difference b]
  exact r181WeightSum_closed _ _ (natCast_pos (TreeN.zero_lt_succ _))

end Rootless
end LocalStar
