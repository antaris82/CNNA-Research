module

public import LocalStar.ResponseGenesisLongitudinalPivotDifference

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b23aj11_scalar_pull_cert :
    polyCheck
      (vv i0 * (vv i1 * vv i2) +
        -(vv i0 * (vv i1 * vv i3)))
      (vv i0 * (vv i1 * (vv i2 + -vv i3))) = true := by
  decide +kernel

theorem b23aj11_scalar_pull (r s x y : QStar) :
    r * (s * x) + -(r * (s * y)) =
      r * (s * (x + -y)) :=
  polyCheck_sound (lookup [r, s, x, y]) b23aj11_scalar_pull_cert

theorem b23aj11_only_second_row
    (a b c d : LV four → QStar) (u w v : LV four)
    (ha : a u = a w) (hc : c u = c w) (hd : d u = d w) :
    comm (wedge a b) (wedge c d) u v +
      -comm (wedge a b) (wedge c d) w v =
      -((b u + -b w) *
        (pair a c * d v + -(pair a d * c v))) := by
  rw [b23aj10v3_wedge_comm_difference, ha, hc, hd]
  simp only [add_neg_cancel, zero_mul, neg_zero, zero_add, add_zero]

theorem b23aj11_only_first_row
    (a b c d : LV four → QStar) (u w v : LV four)
    (hb : b u = b w) (hc : c u = c w) (hd : d u = d w) :
    comm (wedge a b) (wedge c d) u v +
      -comm (wedge a b) (wedge c d) w v =
      (a u + -a w) *
        (pair b c * d v + -(pair b d * c v)) := by
  rw [b23aj10v3_wedge_comm_difference, hb, hc, hd]
  simp only [add_neg_cancel, zero_mul, neg_zero, add_zero]

theorem b23aj11_B12_F13_factor :
    b23aj4F13_23 b23aj2B12 =
      (inv (card (K := QStar) four b15Stage2) *
       inv (card (K := QStar) four b15Stage2)) *
      ((inv (card (K := QStar) four b15Stage3) *
        inv (card (K := QStar) four b15Stage3)) *
        pair (sigR b15Stage2) (sigR b15Stage2)) := by
  have ha : sigR b15Stage2 (LV.leaf q1) =
      sigR b15Stage2 (LV.leaf q2) := by
    rw [b23aj8_stage2_leaf.1, b23aj8_stage2_leaf.2.1]
  have hc : sigR b15Stage3 (LV.leaf q1) =
      sigR b15Stage3 (LV.leaf q2) := by
    rw [b23aj8_stage3_leaf.1, b23aj8_stage3_leaf.2.1]
  change b23aj2B12 (LV.leaf q1) (LV.leaf q3) +
    -b23aj2B12 (LV.leaf q2) (LV.leaf q3) = _
  simp only [b23aj6_B12_bridge]
  rw [b23aj11_scalar_pull]
  rw [b23aj11_only_second_row
    (sigR b15Stage2) (sigR b15Stage1)
    (sigR b15Stage3) (sigR b15Stage2)
    (LV.leaf q1) (LV.leaf q2) (LV.leaf q3) ha hc ha]
  rw [b23aj8_stage1_leaf.1, b23aj8_stage1_leaf.2.1,
    b23aj8_stage2_leaf.2.2.1, b23aj8_stage3_leaf.2.2.1]
  simp only [neg_zero, add_zero, mul_zero, mul_one, one_mul,
    zero_add, neg_neg]

end PLie
end LocalStar
