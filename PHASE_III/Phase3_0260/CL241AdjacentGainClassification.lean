import Phase3_0260.CL241AdjacentOrbitPlane
import Phase3_0221.CL219AdmittedStarClassification

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.AdjacentGainClassification
open AdjacentBalancedSpan

theorem adjacentGainMatchesRegisteredGain (k d : TreeN) :
    adjacentWeight k d = StarCompression.gain k d := by
  let q := r249P k
  let m := r249P d
  let x := r249M k
  let y := r249M d
  have hx : x ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) k
  have hy : y ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) d
  have hqx : q + -𝟙 = x := r249_p_minus_one k
  have hmy : m + -𝟙 = y := r249_p_minus_one d
  have hd : m + -q = y + -x := by
    change (𝟙 + y) + -(𝟙 + x) = y + -x
    rw [neg_add,add_comm (𝟙 : QStar) y,add_assoc y,← add_assoc (𝟙 : QStar),add_neg_cancel,zero_add]
  unfold adjacentWeight StarCompression.gain
  change (inv (q + -𝟙) + -inv (m + -𝟙)) * ((q + -𝟙) * inv q) =
    inv q * ((m + -q) * inv y)
  rw [hqx,hmy,hd,← mul_assoc,mul_comm _ (inv q)]
  apply congrArg (fun z => inv q * z)
  rw [right_distrib,right_distrib,LocalStar.inv_mul_self hx,LocalStar.mul_inv_self hy,
    neg_mul,neg_mul,mul_comm x (inv y)]

theorem adjacentQuarterExactlyAdmitted (k d : TreeN) :
    StarSampling.four (adjacentWeight k d) = 𝟙 ↔ AdmittedStarClassification.admittedPairs k d := by
  rw [adjacentGainMatchesRegisteredGain,AdmittedStarClassification.resonant_iff_admitted]

end LocalStar.Rootless.AdjacentGainClassification
