import Phase3_0271.CosAngle
import Phase3_0271.LagCosine
import Phase3_0271.LagDip
import Phase3_0271.LagOrient

/-!
Discharge the threshold and folding requirements of LagDip at the actual port.
The input to A is the native real phase coordinate, and the threshold for beta
is the exact element (-3 + 2√7)/4. No inverse-trigonometric library is used.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge
open CNNA.PaperEPrototype CNNA.PaperEAngle CNNA.PaperECarry CNNA.PaperELagCoding

namespace CNNA.PaperELag
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal

private theorem first_pos : 𝟘 < ordinate u := by
  change 𝟘 < quarterQ*𝟙 + phaseC*𝟘
  rw [mul_one,mul_zero,add_zero]
  exact quarter_pos

private theorem first_cos : abscissa u = phaseC := by
  change phaseC*𝟙 + -(quarterQ*r162SevenQ*𝟘) = phaseC
  rw [mul_one,mul_zero,neg_zero,add_zero]

theorem phi_eq : D u = A (qconst threeQuarterQ) := by
  unfold D
  rw [orient_pos first_pos]
  apply cosine.same
  rw [eval_neg,eval_const,eval_const,first_cos,phaseC,ofQ_neg,neg_neg]

private theorem beta_threshold :
    eval betaArg = ofQ phaseC + H*S := by
  rw [beta_value,phaseC,ofQ_neg]

private theorem threshold_pos : 𝟘 < eval betaArg := by
  rw [beta_threshold]
  have hh := ofQ_lt_ofQ quarter_pos
  rw [ofQ_zero] at hh
  exact TreeR.lt_trans hh low_lower

theorem beta_pos : 𝟘 < beta := by
  apply cosine.pos
  have hh := ofQ_lt_ofQ threeQuarter_lt_one
  rw [ofQ_one] at hh
  rw [beta_threshold]
  exact TreeR.lt_of_le_of_lt low_upper hh

theorem width : D u + beta < 𝟙 := by
  have hh : D u ≤ beta := by
    rw [phi_eq]
    apply cosine.anti
    rw [eval_const,beta_threshold]
    exact low_upper
  have hv := TreeR.mul_pos threshold_pos threshold_pos
  have ht : -(𝟙:F) < eval (T betaArg) := by
    have hh' := TreeR.add_lt_add_right (-(𝟙:F)) (TreeR.lt_trans hv (above hv))
    rwa [zero_add,← eval_T] at hh'
  have hβ : beta + beta < (𝟙:F) := by
    unfold beta
    rw [positive betaArg (TreeR.le_of_lt threshold_pos),← right_distrib,c109_half_double,
      one_mul]
    exact cosine.lt _ ht
  exact TreeR.lt_of_le_of_lt (TreeR.add_le_add_right beta hh) hβ

def g (i : TreeN) := A (qconst (abscissa (i+s i)))

theorem hg (i : TreeN) :
    (𝟘 < ordinate (i+s i) → g i = 𝟙 + -D (i+s i)) ∧
    (ordinate (i+s i) < 𝟘 → g i = D (i+s i)) := by
  constructor
  · intro h
    unfold g D
    rw [orient_pos h,cosine.opposite,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  · intro h
    unfold g D
    rw [orient_neg (TOField.not_lt_of_le (TOField.le_of_lt h))]

theorem native_projection (i : TreeN) : eval (qconst (abscissa (i+s i))) = v i := by
  rw [eval_const,(phase_add i (s i)).1,ofQ_add,ofQ_mul,ofQ_neg,ofQ_mul,ofQ_mul]
  change _ = ofQ (abscissa i)*ofQ (abscissa (s i)) +
    -((ofQ (ordinate i)*S)*(ofQ (ordinate (s i))*S))
  rw [mul_mul_mul_comm _ S _ S,r162SqrtSevenReal_square,mul_assoc (ofQ r162SevenQ),
    mul_comm (ofQ r162SevenQ)]

theorem htest (i : TreeN) :
    (dip i=true → g i ≤ beta) ∧ (dip i=false → beta ≤ g i) := by
  constructor
  · intro h
    apply cosine.anti
    rw [beta_threshold,native_projection]
    exact TreeR.le_of_lt ((dip_v i).mp h)
  · intro h
    apply cosine.anti
    rw [beta_threshold,native_projection]
    exact TreeR.le_of_not_lt (fun ht => Bool.eq_false_iff.mp h ((dip_v i).mpr ht))

end CNNA.PaperELag
