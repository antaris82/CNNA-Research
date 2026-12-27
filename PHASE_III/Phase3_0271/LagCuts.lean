import Phase3_0271.LagSigns
import Phase3_0270.SeedBounds
import Phase3_0270.Drift
import Phase3_0270.Stereo

/-!
The two decidable cuts of the actual port.  Pulse index i corresponds to the
balance after i+1 blocks.  We use both the deviation and the native angular
projection v; these are linked by the endpoint identity from ElasticPort.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
open CNNA.PaperEPrototype CNNA.IntrinsicCounter
open CNNA.PaperECalibration CNNA.PaperECalibration.SeedBounds

namespace CNNA.PaperELagCoding
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal
local notation "C" => ofQ phaseC
local notation "b" => ordinate
local notation "twoQ" => ((𝟙 : QStar)+𝟙)

def offset (i : TreeN) : Quad := (halfQ,twoQ*(b i * b (s i)))
def dip (i : TreeN) : Bool := !(@decide _ (decideNonneg (offset i)))

theorem cut_shift (i : TreeN) : cut i = true ↔ 𝟘 < shift (s i) := by
  rw [cut_iff,shift_prefix]
  have ht : (𝟘 : QStar) < twoQ :=
    TOField.lt_trans TOField.zero_lt_one (TOField.lt_add_of_pos_right TOField.zero_lt_one)
  constructor
  · intro h
    have hh := ofQ_lt_ofQ (TOField.mul_pos ht h)
    rw [ofQ_zero] at hh
    exact TreeR.mul_pos hh r162SqrtSevenReal_pos
  · intro h
    rcases TOField.lt_or_le 𝟘 (b i * b (s i)) with he|he
    · exact he
    have hh := ofQ_le_ofQ (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ht) he)
    rw [mul_zero,ofQ_zero] at hh
    have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) hh
    rw [mul_zero,mul_comm S] at hl
    exact False.elim (TreeR.not_lt_of_le hl h)

private theorem negative_test (a : Quad) : (!(@decide _ (decideNonneg a))) = true ↔ eval a < 𝟘 := by
  letI := decideNonneg a
  change (!decide (𝟘 ≤ eval a)) = true ↔ _
  rw [Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · intro hn
    have he : eval a ≠ 𝟘 := fun h => hn (h ▸ TreeR.le_refl _)
    rcases eval_apart_zero _ he with h|h
    · exact h
    · exact False.elim (hn (TreeR.le_of_lt h))
  · exact fun h g => TreeR.not_lt_of_le g h

theorem dip_shift (i : TreeN) : dip i = true ↔ shift (s i) < -H := by
  rw [dip,negative_test,shift_prefix]
  change ofQ halfQ + ofQ (twoQ*(b i*b (s i)))*S < 𝟘 ↔ _
  rw [halfR_agree,add_comm H,← neg_neg H,sublt,zero_add,neg_neg]
  rfl

theorem projected_deviation (i : TreeN) : S*shift (s i) = C + -v i := by
  have he := ElasticPort.summed i
  rw [Stereo.shift_eq] at he
  have hc : cl104C o = C := binary_first
  rw [hc] at he
  exact he

private theorem scale_lt {x y : F} : S*x < S*y ↔ x < y := by
  constructor
  · intro he
    have hh := TreeR.mul_lt_mul_of_pos_left reciprocal_pos he
    rwa [← mul_assoc,← mul_assoc,reciprocal_ok,one_mul,one_mul] at hh
  · exact TreeR.mul_lt_mul_of_pos_left r162SqrtSevenReal_pos

theorem cut_v (i : TreeN) : cut i = true ↔ v i < C := by
  rw [cut_shift,← scale_lt,mul_zero,projected_deviation,ltgap]

theorem dip_v (i : TreeN) : dip i = true ↔ C+H*S < v i := by
  rw [dip_shift,← scale_lt,mul_neg,projected_deviation,sublt,mul_comm S H]
  constructor
  · intro he
    have hh := TreeR.add_lt_add_right (H*S) he
    rwa [add_right_comm (-(H*S)),neg_add_cancel,zero_add] at hh
  · intro he
    have hh := TreeR.add_lt_add_right (-(H*S)) he
    rwa [add_assoc,add_neg_cancel,add_zero,add_comm (v i)] at hh

theorem deviation_range (i : TreeN) : -(𝟙 : F) < shift (s i) ∧ shift (s i) < H := by
  have hp := ofQ_lt_ofQ threeQuarter_pos
  rw [ofQ_zero] at hp
  have hh := ofQ_lt_ofQ threeQuarter_lt_one
  rw [ofQ_one] at hh
  have hc : C = -ofQ threeQuarterQ := ofQ_neg _
  have hx : (𝟙:F) < S*H := by
    have hh' := TreeR.mul_lt_mul_of_pos_left c109_half_pos root_gt_two
    rwa [half_cancel,mul_comm H] at hh'
  constructor
  · rw [← scale_lt,mul_neg,mul_one,projected_deviation,hc]
    have hm := pluslt (strictneg hh) (negative (phase_bounds apparatus.out i).1)
    rw [← neg_add] at hm
    exact TreeR.lt_trans (strictneg root_gt_two) hm
  · rw [← scale_lt,projected_deviation,hc]
    have hm := pluslt (strictneg hp) (phase_bounds apparatus.out i).2
    rw [neg_zero,zero_add] at hm
    exact TreeR.lt_trans hm hx

theorem cut_dip (i : TreeN) (hc : cut i = true) : dip i = false := by
  apply Bool.eq_false_iff.mpr
  intro hd
  have hh := strictneg c109_half_pos
  rw [neg_zero] at hh
  exact TreeR.lt_irrefl _ (TreeR.lt_trans ((cut_shift _).mp hc)
    (TreeR.lt_trans ((dip_shift _).mp hd) hh))

end CNNA.PaperELagCoding
