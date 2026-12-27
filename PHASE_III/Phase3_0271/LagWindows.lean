import Phase3_0271.LagCuts

/-!
Native finite geometry of the low cut. The real part of the product of successive
unit port coordinates has recurrence vᵢ + vᵢ₊₂ = vᵢ₊₁/4. The bounds below exclude
two low cuts at distance two and force a low cut in the centre of every gap four.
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
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal
local notation "C" => ofQ phaseC
local notation "A" => ofQ threeQuarterQ
local notation "Q" => ofQ quarterQ
local notation "R" => ffFoilAdjacentCoord o
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "twoQ" => ((𝟙 : QStar)+𝟙)
local notation "tri" => (twoQ+𝟙)

private theorem square_step :
    (M R R).1 + (M R R).1 = Q := by
  have hu : R.1*R.1+R.2*R.2=(𝟙:F) := c109_coord_unit o apparatus.out
  have he : R.1*R.1 + -(R.2*R.2) = (R.1*R.1+R.1*R.1)+ -𝟙 := by
    rw [← hu,neg_add,add_assoc,← add_assoc (R.1*R.1) (-(R.1*R.1)),add_neg_cancel,zero_add]
  have hc : (phaseC*phaseC+phaseC*phaseC+ -𝟙)+(phaseC*phaseC+phaseC*phaseC+ -𝟙) = quarterQ := by
    have hh : halfQ*halfQ = quarterQ := by
      calc
        halfQ*halfQ = halfQ*(quarterQ+quarterQ) := by rw [quarter_double]
        _ = quarterQ := by rw [left_distrib,← right_distrib,half_double,one_mul]
    have he : phaseC*phaseC = halfQ+quarterQ*quarterQ := by
      rw [phaseC,neg_mul,mul_neg,neg_neg,threeQuarterQ,right_distrib,left_distrib,
        left_distrib halfQ,hh,mul_comm halfQ quarterQ,add_right_comm,add_assoc,
        add_right_comm (quarterQ*halfQ),← right_distrib,quarter_double,hh,quarter_double,add_comm]
    rw [he,add_add_add_comm halfQ (quarterQ*quarterQ) halfQ (quarterQ*quarterQ),half_double,← right_distrib,quarter_double,add_right_comm 𝟙 (halfQ*quarterQ) (-𝟙),
      add_neg_cancel,zero_add,← right_distrib,half_double,one_mul]
  change R.1*R.1 + -(R.2*R.2) + (R.1*R.1 + -(R.2*R.2)) = Q
  rw [he,binary_first,← ofQ_mul,← ofQ_add,← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_add,hc]

private theorem regroup (r x y : r173RotationCoord) :
    M (M r x) (M r y) = M (M r r) (M x y) := by
  rw [r173Rotation_mul_assoc,← r173Rotation_mul_assoc x,r173Rotation_mul_comm x,
    r173Rotation_mul_assoc r x,r173Rotation_mul_assoc]

private theorem reflect (r : r173RotationCoord) : M (I r) (I r) = I (M r r) := by
  apply Prod.ext
  · change r.1*r.1 + -(-r.2 * -r.2) = r.1*r.1 + -(r.2*r.2)
    rw [neg_mul,mul_neg,neg_neg]
  · change -r.2*r.1 + r.1*(-r.2) = -(r.2*r.1+r.1*r.2)
    rw [neg_mul,mul_neg,neg_add]

theorem column_law (i : TreeN) : v i + v (s (s i)) = Q*v (s i) := by
  let y := M (z (s i)) (z (s (s i)))
  have ha : v i = (M (I (M R R)) y).1 := by
    change (M (z i) (z (s i))).1 = _
    rw [← reflect,← show M (M (I R) (z (s i))) (M (I R) (z (s (s i)))) = M (M (I R) (I R)) y
      from regroup _ _ _,← retreat apparatus.out i,← retreat apparatus.out (s i)]
  have hb : v (s (s i)) = (M (M R R) y).1 := by
    change (M (z (s (s i))) (z (s (s (s i))))).1 = _
    rw [← show M (M R (z (s i))) (M R (z (s (s i)))) = M (M R R) y from regroup _ _ _,
      ← advance apparatus.out (s (s i)),← advance apparatus.out (s i)]
  rw [ha,hb]
  change ((M R R).1*y.1 + -(-(M R R).2*y.2)) + ((M R R).1*y.1 + -((M R R).2*y.2)) = Q*y.1
  rw [neg_mul,neg_neg,add_add_add_comm,add_neg_cancel,add_zero,← right_distrib,square_step]

theorem low_lower : Q < C+H*S := by
  have hh := TreeR.mul_lt_mul_of_pos_left c109_half_pos root_gt_two
  rw [half_cancel] at hh
  have he := ltplus (TreeR.le_refl C) hh
  have hm : C+𝟙 = Q := by
    rw [phaseC,ofQ_neg,← ofQ_one,← quarter_complement,ofQ_add,add_left_comm,neg_add_cancel,add_zero]
  rwa [hm] at he

theorem low_upper : C+H*S ≤ A := by
  have hx : 𝟘 ≤ eval (tri,-𝟙) :=
    of_decide_eq_true (inst := decideNonneg _) (by decide +kernel)
  change 𝟘 ≤ ofQ tri + ofQ (-𝟙) * S at hx
  rw [ofQ_neg,ofQ_one,neg_mul,one_mul] at hx
  have hm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (legap.mp hx)
  have he := TreeR.add_le_add_left C hm
  have hr : phaseC+halfQ*tri = threeQuarterQ :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  rwa [← halfR_agree,← ofQ_mul,← ofQ_add,hr,halfR_agree] at he

private theorem q_pos : (𝟘 : F) < Q := by
  rw [← ofQ_zero]
  exact ofQ_lt_ofQ quarter_pos

theorem dip_spacing (i : TreeN) (hi : dip i = true) : dip (s (s i)) = false := by
  apply Bool.eq_false_iff.mpr
  intro hj
  have hh (n : TreeN) (h : dip n = true) := TreeR.lt_trans low_lower ((dip_v n).mp h)
  have he := pluslt (hh _ hi) (TreeR.le_of_lt (hh _ hj))
  rw [column_law] at he
  have hm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt q_pos)
    (phase_bounds apparatus.out (s i)).1
  rw [mul_one] at hm
  have hl := TreeR.add_lt_add_right Q q_pos
  rw [zero_add] at hl
  exact TreeR.not_lt_of_le hm (TreeR.lt_trans hl he)

local notation "r" => (twoQ+ -(quarterQ*quarterQ))
private theorem outer (i : TreeN) :
    v i + v (s (s (s (s i)))) = -(ofQ r*v (s (s i))) := by
  have he := congrArg (fun x : F => x + (v (s (s i))+v (s (s (s (s i)))))) (column_law i)
  change (v i+v (s (s i))) + (v (s (s i))+v (s (s (s (s i))))) =
    Q*v (s i)+(v (s (s i))+v (s (s (s (s i))))) at he
  have ht := congrArg (fun x : F => Q*v (s i)+x) (column_law (s (s i)))
  replace he := he.trans ht
  rw [← left_distrib,column_law (s i),← mul_assoc,add_comm (v (s (s i))) (v (s (s (s (s i))))),
    add_add_add_comm] at he
  apply add_right_cancel (c := v (s (s i))+v (s (s i)))
  rw [he,ofQ_add,ofQ_neg,ofQ_mul,ofQ_add,ofQ_one,right_distrib,neg_mul,
    right_distrib,one_mul,neg_add,neg_neg,add_right_comm,neg_add_cancel,zero_add]

theorem cut_sandwich (i : TreeN) (ha : cut i = true) (hb : cut (s (s (s (s i)))) = true) :
    dip (s (s i)) = true := by
  have hh := pluslt ((cut_v i).mp ha) (TreeR.le_of_lt ((cut_v _).mp hb))
  rw [outer,phaseC,ofQ_neg,← neg_add] at hh
  have hm := strictneg hh
  rw [neg_neg,neg_neg] at hm
  have hz : (𝟘:F) ≤ ofQ r := by
    have hg := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt quarter_pos)
      (TOField.le_of_lt quarter_lt_one)
    rw [mul_one] at hg
    have ht : quarterQ*quarterQ ≤ twoQ := TOField.le_trans hg (TOField.le_trans
      (TOField.le_of_lt quarter_lt_one) (TOField.le_add_of_nonneg_right TOField.zero_le_one))
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.sub_nonneg_of_le ht)
  have hl : ofQ r*A ≤ A+A := by
    have hh := TOField.neg_le_neg (TOField.le_of_lt (TOField.mul_pos quarter_pos quarter_pos))
    rw [neg_zero] at hh
    have ht := TOField.add_le_add_left twoQ hh
    rw [add_zero] at ht
    have hp := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt threeQuarter_pos) ht
    rw [right_distrib 𝟙,one_mul] at hp
    rw [← ofQ_mul,← ofQ_add]
    exact ofQ_le_ofQ hp
  apply Decidable.byContradiction
  intro hn
  have hx := TreeR.le_of_not_lt (fun h => hn ((dip_v _).mpr h))
  have hg := TreeR.mul_le_mul_of_nonneg_left hz (TreeR.le_trans hx low_upper)
  exact TreeR.not_lt_of_le (TreeR.le_trans hg hl) hm

end CNNA.PaperELagCoding
