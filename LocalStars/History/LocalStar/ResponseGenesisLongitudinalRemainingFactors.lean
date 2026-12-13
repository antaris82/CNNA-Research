module

public import LocalStar.ResponseGenesisLongitudinalPivotFactorization

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b23aj12_B13_F13_factor :
    b23aj4F13_23 b23aj2B13 =
      (inv (card (K := QStar) four b15Stage2) *
       inv (card (K := QStar) four b15Stage2)) *
      ((inv (card (K := QStar) four b15Stage4) *
        inv (card (K := QStar) four b15Stage4)) *
        -(pair (sigR b15Stage2) (sigR b15Stage4) +
          -pair (sigR b15Stage2) (sigR b15Stage3))) := by
  have ha : sigR b15Stage2 (LV.leaf q1) =
      sigR b15Stage2 (LV.leaf q2) := by
    rw [b23aj8_stage2_leaf.1, b23aj8_stage2_leaf.2.1]
  have hc : sigR b15Stage4 (LV.leaf q1) =
      sigR b15Stage4 (LV.leaf q2) := by
    rw [b23aj8_stage4_leaf.1, b23aj8_stage4_leaf.2.1]
  have hd : sigR b15Stage3 (LV.leaf q1) =
      sigR b15Stage3 (LV.leaf q2) := by
    rw [b23aj8_stage3_leaf.1, b23aj8_stage3_leaf.2.1]
  change b23aj2B13 (LV.leaf q1) (LV.leaf q3) +
    -b23aj2B13 (LV.leaf q2) (LV.leaf q3) = _
  simp only [b23aj6_B13_bridge]
  rw [b23aj11_scalar_pull]
  rw [b23aj11_only_second_row
    (sigR b15Stage2) (sigR b15Stage1)
    (sigR b15Stage4) (sigR b15Stage3)
    (LV.leaf q1) (LV.leaf q2) (LV.leaf q3) ha hc hd]
  rw [b23aj8_stage1_leaf.1, b23aj8_stage1_leaf.2.1,
    b23aj8_stage3_leaf.2.2.1, b23aj8_stage4_leaf.2.2.1]
  simp only [neg_zero, add_zero, mul_one, one_mul]

theorem b23aj12_B13_F14_factor :
    b23aj4F14_24 b23aj2B13 =
      (inv (card (K := QStar) four b15Stage2) *
       inv (card (K := QStar) four b15Stage2)) *
      ((inv (card (K := QStar) four b15Stage4) *
        inv (card (K := QStar) four b15Stage4)) *
        pair (sigR b15Stage2) (sigR b15Stage3)) := by
  have ha : sigR b15Stage2 (LV.leaf q1) =
      sigR b15Stage2 (LV.leaf q2) := by
    rw [b23aj8_stage2_leaf.1, b23aj8_stage2_leaf.2.1]
  have hc : sigR b15Stage4 (LV.leaf q1) =
      sigR b15Stage4 (LV.leaf q2) := by
    rw [b23aj8_stage4_leaf.1, b23aj8_stage4_leaf.2.1]
  have hd : sigR b15Stage3 (LV.leaf q1) =
      sigR b15Stage3 (LV.leaf q2) := by
    rw [b23aj8_stage3_leaf.1, b23aj8_stage3_leaf.2.1]
  change b23aj2B13 (LV.leaf q1) (LV.leaf q4) +
    -b23aj2B13 (LV.leaf q2) (LV.leaf q4) = _
  simp only [b23aj6_B13_bridge]
  rw [b23aj11_scalar_pull]
  rw [b23aj11_only_second_row
    (sigR b15Stage2) (sigR b15Stage1)
    (sigR b15Stage4) (sigR b15Stage3)
    (LV.leaf q1) (LV.leaf q2) (LV.leaf q4) ha hc hd]
  rw [b23aj8_stage1_leaf.1, b23aj8_stage1_leaf.2.1,
    b23aj8_stage3_leaf.2.2.2, b23aj8_stage4_leaf.2.2.2]
  simp only [neg_zero, add_zero, mul_zero, mul_one, one_mul,
    neg_neg, zero_add]

theorem b23aj12_B13_F24_factor :
    b23aj4F24_34 b23aj2B13 =
      (inv (card (K := QStar) four b15Stage2) *
       inv (card (K := QStar) four b15Stage2)) *
      ((inv (card (K := QStar) four b15Stage4) *
        inv (card (K := QStar) four b15Stage4)) *
        -(pair (sigR b15Stage1) (sigR b15Stage3))) := by
  have hb : sigR b15Stage1 (LV.leaf q2) =
      sigR b15Stage1 (LV.leaf q3) := by
    rw [b23aj8_stage1_leaf.2.1, b23aj8_stage1_leaf.2.2.1]
  have hc : sigR b15Stage4 (LV.leaf q2) =
      sigR b15Stage4 (LV.leaf q3) := by
    rw [b23aj8_stage4_leaf.2.1, b23aj8_stage4_leaf.2.2.1]
  have hd : sigR b15Stage3 (LV.leaf q2) =
      sigR b15Stage3 (LV.leaf q3) := by
    rw [b23aj8_stage3_leaf.2.1, b23aj8_stage3_leaf.2.2.1]
  change b23aj2B13 (LV.leaf q2) (LV.leaf q4) +
    -b23aj2B13 (LV.leaf q3) (LV.leaf q4) = _
  simp only [b23aj6_B13_bridge]
  rw [b23aj11_scalar_pull]
  rw [b23aj11_only_first_row
    (sigR b15Stage2) (sigR b15Stage1)
    (sigR b15Stage4) (sigR b15Stage3)
    (LV.leaf q2) (LV.leaf q3) (LV.leaf q4) hb hc hd]
  rw [b23aj8_stage2_leaf.2.1, b23aj8_stage2_leaf.2.2.1,
    b23aj8_stage3_leaf.2.2.2, b23aj8_stage4_leaf.2.2.2]
  simp only [neg_zero, add_zero, mul_zero, mul_one, one_mul, zero_add]

theorem b23aj12_B23_F24_factor :
    b23aj4F24_34 b23aj2B23 =
      (inv (card (K := QStar) four b15Stage3) *
       inv (card (K := QStar) four b15Stage3)) *
      ((inv (card (K := QStar) four b15Stage4) *
        inv (card (K := QStar) four b15Stage4)) *
        pair (sigR b15Stage3) (sigR b15Stage3)) := by
  have ha : sigR b15Stage3 (LV.leaf q2) =
      sigR b15Stage3 (LV.leaf q3) := by
    rw [b23aj8_stage3_leaf.2.1, b23aj8_stage3_leaf.2.2.1]
  have hc : sigR b15Stage4 (LV.leaf q2) =
      sigR b15Stage4 (LV.leaf q3) := by
    rw [b23aj8_stage4_leaf.2.1, b23aj8_stage4_leaf.2.2.1]
  change b23aj2B23 (LV.leaf q2) (LV.leaf q4) +
    -b23aj2B23 (LV.leaf q3) (LV.leaf q4) = _
  simp only [b23aj6_B23_bridge]
  rw [b23aj11_scalar_pull]
  rw [b23aj11_only_second_row
    (sigR b15Stage3) (sigR b15Stage2)
    (sigR b15Stage4) (sigR b15Stage3)
    (LV.leaf q2) (LV.leaf q3) (LV.leaf q4) ha hc ha]
  rw [b23aj8_stage2_leaf.2.1, b23aj8_stage2_leaf.2.2.1,
    b23aj8_stage3_leaf.2.2.2, b23aj8_stage4_leaf.2.2.2]
  simp only [neg_zero, add_zero, mul_zero, mul_one, one_mul,
    neg_neg, zero_add]

end PLie
end LocalStar
