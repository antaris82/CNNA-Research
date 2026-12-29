import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField LocalStar LocalStar.Rootless

namespace CNNA.Contrast

set_option warningAsError true

local notation "twoQ" => (𝟙 + 𝟙 : QStar)
local notation "threeQ" => (𝟙 + twoQ)
local notation "fourQ" => (twoQ * twoQ)

def signal (x : QStar) : QStar := fourQ * ((𝟙 + -x) * x)

theorem angle_cap (b d k : TreeN) (h : TreeN.PathLT b d) :
    (r249P b + 𝟙) * r249Lambda b d k < 𝟙 := by
    have hu : 𝟙 < r249P b := lt_add_of_pos_right (natCast_pos (TreeN.zero_lt_succ b))
    have hv : 𝟘 ≤ r249P d + -𝟙 := by
        rw [r249_p_minus_one]
        exact natCast_nonneg _
    have hl := r249C_lambda_closed b d k
    change ((r249P b + 𝟙)*(r249P d + -𝟙))*r249Lambda b d k =
        (r249P d + -r249P b)*(𝟙 + -(_*_)) at hl
    have hc : 𝟙 + -(omegaNoteDecay (TreeN.succ b) k * omegaNoteDecay (TreeN.succ b) k) ≤ 𝟙 := by
        have ht := add_le_add_left (𝟙 : QStar)
            (neg_le_neg (LocalStar.mul_self_nonneg (omegaNoteDecay (TreeN.succ b) k)))
        rw [neg_zero, add_zero] at ht
        exact ht
    have hr := mul_le_mul_of_nonneg_left (le_of_lt (r249C_QmP_pos b d h)) hc
    rw [mul_one] at hr
    have hx := lt_of_le_of_lt hr (add_lt_add_left (r249P d) (neg_lt_neg hu))
    rw [← hl, mul_comm (r249P b + 𝟙), mul_assoc] at hx
    intro he
    have hi := mul_le_mul_of_nonneg_left hv he
    rw [mul_one] at hi
    exact hx hi

theorem strict_third (b d k : TreeN) (h : TreeN.PathLT b d) :
    threeQ * r249Lambda b d k < 𝟙 := by
    have hh : TreeN.PathLE TreeN.two (r248Arity b) :=
        .succ_le _ _ (.succ_le _ _ (TreeN.zero_le b))
    have hp : twoQ ≤ r249P b := by
        have he := natCast_le (K := QStar) hh
        change 𝟙 + natCast (K := QStar) TreeN.one ≤ r249P b at he
        rwa [natCast_one] at he
    have hl := add_le_add_right (𝟙 : QStar) hp
    rw [add_comm twoQ 𝟙] at hl
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (r249C_lambda_nonneg b d (TreeN.le_of_lt h) k) hl) (angle_cap b d k h)

theorem gap (x y : QStar) (hx : threeQ*x < 𝟙) (hy : threeQ*y < 𝟙) :
    𝟙 ≤ threeQ * (𝟙 + -(x+y)) := by
    rw [left_distrib, mul_one, mul_neg, left_distrib]
    apply le_sub_iff_add_le
    exact add_le_add_left _ (add_le_add (le_of_lt hx) (le_of_lt hy))

theorem gap_nonneg (x y : QStar) (hx : threeQ*x < 𝟙) (hy : threeQ*y < 𝟙) :
    𝟘 ≤ 𝟙 + -(x+y) := by
    have hp : (𝟘 : QStar) < threeQ := lt_trans zero_lt_one
        (lt_add_of_pos_right (lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)))
    have he := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos hp)) (gap x y hx hy)
    rw [inv_mul_mul_self (ne_zero_of_pos hp), mul_one] at he
    exact le_trans (le_of_lt (inv_pos hp)) he

theorem square_identity (x : QStar) :
    (𝟙 + -(x+x)) * (𝟙 + -(x+x)) = 𝟙 + -signal x := by
    have ha : (x+x) * (x+x) = fourQ * (x*x) := by
        rw [mul_mul_mul_comm twoQ twoQ x x, two_mul']
    have hb : (x+x) + (x+x) = fourQ * x := by rw [mul_assoc, two_mul', two_mul']
    rw [right_distrib, one_mul, neg_mul, left_distrib, mul_one, mul_neg, ha,
        neg_add (x+x) (-(fourQ * (x*x))), neg_neg, ← add_assoc, add_assoc 𝟙, ← neg_add, hb,
        signal, right_distrib (𝟙 : QStar) (-x) x, one_mul, neg_mul, left_distrib fourQ, mul_neg, neg_add (fourQ*x), neg_neg, add_assoc]

theorem difference (x y : QStar) :
    signal x + -signal y = fourQ * ((𝟙 + -(x+y)) * (x + -y)) := by
    have h : (x+y)*(x + -y) = x*x + -(y*y) := by
        rw [left_distrib, mul_neg, right_distrib, right_distrib, mul_comm y x,
            neg_add, add_assoc, ← add_assoc (x*y), add_neg_cancel, zero_add]
    rw [signal, signal, ← mul_neg, ← left_distrib, right_distrib (𝟙 : QStar) (-(x+y)),
        one_mul, neg_mul, h, right_distrib (𝟙 : QStar) (-x), one_mul, neg_mul, right_distrib (𝟙 : QStar) (-y),
        one_mul, neg_mul, neg_add y, neg_neg, neg_add (x*x), neg_neg, add_add_add_comm x (-(x*x))]

theorem stability (x y : QStar) (hx : threeQ*x < 𝟙) (hy : threeQ*y < 𝟙) :
    fourQ * abs (x + -y) ≤ threeQ * abs (signal x + -signal y) := by
    rw [difference, abs_mul, abs_mul (𝟙 + -(x+y)), abs_of_zero_le (gap_nonneg x y hx hy),
        abs_of_zero_le (LocalStar.mul_self_nonneg twoQ), mul_left_comm threeQ, ← mul_assoc threeQ]
    have he := mul_le_mul_of_nonneg_right (abs_nonneg (x + -y)) (gap x y hx hy)
    rw [one_mul] at he
    exact mul_le_mul_of_nonneg_left (LocalStar.mul_self_nonneg twoQ) he

end CNNA.Contrast
