import Phase3_0261.CL288OmegaTerminalDecision

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless LocalStar.SComplex
open CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit CNNA.PaperFSibling
open CNNA.PaperFEventWindow CNNA.TerminalTail CNNA.OmegaTerminalDecision

namespace CNNA.PaperB.BinaryMajority

local notation "F" => TreeR QStar
local notation "U" => r173RotationOne
local notation "M" => r173RotationMul
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "R" => nativeOutletSurvival TreeN.zero

def ordinate : F := r84C_sqrtR (𝟙 + -(H * H))

theorem binary_contrast : contrastRoot o = H := by
    change ofQ (inv (natCast (K := QStar) (TreeN.one + TreeN.one))) =
        ofQ (inv (𝟙 + 𝟙 : QStar))
    rw [natCast_add, natCast_one]

private theorem half_pair (x : F) : x * H + x * H = x := by
    rw [← left_distrib, c109_half_double, mul_one]

private theorem radicand : (𝟘 : F) ≤ 𝟙 + -(H * H) := by
    have e := contrastRoot_bound o
    rwa [binary_contrast] at e

theorem ordinate_square : ordinate * ordinate = H + H * H := by
    have e := r84C_sqrtR_square _ radicand
    change ordinate * ordinate = 𝟙 + -(H * H) at e
    calc
        ordinate * ordinate = 𝟙 + -(H * H) := e
        _ = (H + H) + -(H * H) := by rw [c109_half_double]
        _ = H + H * H := by
            have hh : H + -(H * H) = H * H := by
                calc
                    H + -(H * H) = (H * H + H * H) + -(H * H) := by rw [half_pair]
                    _ = H * H := by rw [add_assoc, add_neg_cancel, add_zero]
            rw [add_assoc, hh]

theorem ordinate_gt_half : H < ordinate := by
    have hpos := TreeR.mul_pos c109_half_pos c109_half_pos
    have lo := TreeR.add_lt_add_right H hpos
    rw [zero_add, add_comm (H * H) H, ← ordinate_square] at lo
    have hu : ordinate ≤ 𝟙 := (unit_coord_bounds (mode H) (mode_unit H radicand)).1
    have hn : (𝟘 : F) ≤ ordinate := r84C_sqrtR_nonneg _
    have hi := TreeR.mul_le_mul_of_nonneg_left hn hu
    rw [mul_one] at hi
    exact TreeR.lt_of_lt_of_le lo hi

private theorem ratio_binary : ratio o = (ordinate, H) := by
    have h0 : r84C_sqrtR 𝟘 = 𝟘 :=
        (r84C_sqrtR_unique 𝟘 𝟘 (TreeR.le_refl _) (TreeR.le_refl _) (zero_mul _)).symm
    have h1 : r84C_sqrtR 𝟙 = 𝟙 :=
        (r84C_sqrtR_unique 𝟙 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
            (TreeR.le_of_lt TreeR.zero_lt_one) (one_mul _)).symm
    have hc : collectiveRoot o = 𝟘 := by
        unfold collectiveRoot gapRoot
        rw [binary_contrast, c109_half_double, add_neg_cancel, h0, mul_zero]
    have hi : r173RotationInv (mode 𝟘) = U := by
        change (r84C_sqrtR (𝟙 + -((𝟘 : F) * 𝟘)), -(𝟘 : F)) = ((𝟙 : F), (𝟘 : F))
        rw [zero_mul, neg_zero, add_zero, h1]
    change ratio o = mode H
    rw [ratio, binary_contrast, hc, hi, r173Rotation_mul_one]

private theorem real_part : ordinate * ordinate + -(H * H) = H := by
    rw [ordinate_square, add_assoc, add_neg_cancel, add_zero]

theorem binary_phase : siblingPhase o = (-H, ordinate) := by
    have h1 : csq (ordinate, H) = (H, ordinate) := by
        apply Prod.ext
        · exact real_part
        · change H * ordinate + ordinate * H = ordinate
          rw [mul_comm H ordinate, half_pair]
    have h2 : csq (H, ordinate) = (-H, ordinate) := by
        apply Prod.ext
        · change H * H + -(ordinate * ordinate) = -H
          rw [← neg_sub_eq (ordinate * ordinate) (H * H), real_part]
        · change ordinate * H + H * ordinate = ordinate
          rw [mul_comm H ordinate, half_pair]
    rw [siblingPhase, ratio_binary, h1, h2]

theorem binary_observation : (csq (siblingPhase o)).2 = -ordinate := by
    rw [binary_phase]
    change ordinate * -H + -H * ordinate = -ordinate
    rw [mul_comm (-H) ordinate, mul_neg, ← neg_add, half_pair]

private theorem reserve_bound : R + R ≤ H := by
    have hr : R ≤ ofQ CNNA.PaperFNativeBinary.quarterQ := by
        rw [smallest_survival]
        exact ofQ_le_ofQ (TOField.eps_le_eps
            (TreeN.le_add (s TreeN.one) (s (s (s TreeN.one)))))
    have hd := TreeR.add_le_add hr hr
    rwa [← ofQ_add, CNNA.PaperFNativeBinary.quarter_double,
        CNNA.PaperFNativeBinary.halfR_agree] at hd

private theorem strict_margin : R * R < (𝟙 + -R) * (R * ordinate) := by
    have hp := (native_outlet_survival_interval o).1
    have hle := TreeR.add_le_add_left R (TreeR.le_of_lt hp)
    rw [add_zero] at hle
    have hr := TreeR.le_trans hle reserve_bound
    have he := TreeR.add_le_add_right (-R) (TreeR.add_le_add_left H hr)
    rw [add_assoc, add_neg_cancel, add_zero, c109_half_double] at he
    have hq := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) reserve_bound
    rw [left_distrib, mul_comm H R, half_pair] at hq
    have hc := TreeR.mul_lt_mul_of_pos_left c109_half_pos ordinate_gt_half
    have hn : (𝟘 : F) ≤ ordinate := r84C_sqrtR_nonneg _
    have hu := TreeR.mul_le_mul_of_nonneg_left hn he
    rw [mul_comm ordinate H, mul_comm ordinate (𝟙 + -R)] at hu
    have hv := TreeR.lt_of_le_of_lt hq (TreeR.lt_of_lt_of_le hc hu)
    rw [mul_left_comm (𝟙 + -R) R ordinate]
    exact TreeR.mul_lt_mul_of_pos_left hp hv

private theorem register_gap (n : TreeN) :
        leftRead o n + -rightRead o n = (outletFiniteMoment R (siblingPhase o) n).2 := by
    have unit : csq U = U := r173Rotation_mul_one U
    have h := outlet_register_prefix R U (siblingPhase o) n
    have hl := (read_model o n).1.trans h.1
    have hr := (read_model o n).2.trans h.2.1
    rw [unit, r173Rotation_mul_comm U, r173Rotation_mul_one] at hl hr
    rw [hl, hr, ← neg_mul, ← right_distrib, CRing.add_sub_add_left, neg_neg,
        right_distrib, half_pair]

private theorem moment_imag (n : TreeN) :
        (outletFiniteMoment R (siblingPhase o) n).2 =
        (𝟙 + -R) * (sumPower (M (creal R) (csq (siblingPhase o))) n).2 := by
    exact congrArg Prod.snd
        (creal_scale (𝟙 + -R) (sumPower (M (creal R) (csq (siblingPhase o))) n))

private theorem two_terms (z : r173RotationCoord) :
        (sumPower z (s TreeN.one)).2 = z.2 := by
    change (r240Powers z TreeN.one).2 + ((𝟘 : F) + 𝟘) = z.2
    rw [r240_power_one, add_zero, add_zero]

theorem two_term_gap :
        rightRead o (s TreeN.one) + -leftRead o (s TreeN.one) =
            (𝟙 + -R) * (R * ordinate) := by
    have he : (M (creal R) (csq (siblingPhase o))).2 = R * -ordinate := by
        rw [creal_scale]
        change R * (csq (siblingPhase o)).2 = R * -ordinate
        rw [binary_observation]
    calc
        rightRead o (s TreeN.one) + -leftRead o (s TreeN.one) =
                -(leftRead o (s TreeN.one) + -rightRead o (s TreeN.one)) :=
            (neg_sub_eq _ _).symm
        _ = (𝟙 + -R) * (R * ordinate) := by
            rw [register_gap, moment_imag, two_terms, he, mul_neg, mul_neg, neg_neg]

theorem early_ties :
        leftRead o o = rightRead o o ∧
        leftRead o TreeN.one = rightRead o TreeN.one := by
    constructor
    · apply (sub_eq_zero_iff _ _).mp
      rw [register_gap, moment_imag]
      exact mul_zero _
    · apply (sub_eq_zero_iff _ _).mp
      rw [register_gap, moment_imag]
      change (𝟙 + -R) * ((𝟘 : F) + 𝟘) = 𝟘
      rw [add_zero, mul_zero]

private theorem right_criterion (n : TreeN) :
        H < rightRead o n ↔ leftRead o n + reserve o n < rightRead o n := by
    apply half_majority
    rw [add_comm (rightRead o n) (leftRead o n), read_budget]

theorem right_after_two (n : TreeN) (hn : TreeN.PathLE (s TreeN.one) n) :
        leftRead o n + reserve o n < rightRead o n := by
    have hg := strict_margin
    rw [← two_term_gap] at hg
    have hs := TreeR.add_lt_add_right (leftRead o (s TreeN.one)) hg
    rw [add_assoc (rightRead o (s TreeN.one)), neg_add_cancel, add_zero,
        add_comm (R * R)] at hs
    have ht : reserve o (s TreeN.one) = R * R := by
        change R * (R * 𝟙) = R * R
        rw [mul_one]
    rw [← ht] at hs
    have hm : rightRead o (s TreeN.one) ≤ rightRead o n := by
        rw [(read_model o (s TreeN.one)).2, (read_model o n).2]
        exact (sums_mono o U (siblingPhase o) r173Rotation_one_unit
            (siblingPhase_unit o) (s TreeN.one) n hn).2
    exact (right_criterion n).mp
        (TreeR.lt_of_lt_of_le ((right_criterion (s TreeN.one)).mpr hs) hm)

theorem locked_exactly_from_two (n : TreeN) :
        Locked (leftRead o n) (rightRead o n) (reserve o n) ↔
            TreeN.PathLE (s TreeN.one) n := by
    constructor
    · intro hl
      cases TreeN.le_or_lt (s TreeN.one) n with
      | inl he => exact he
      | inr he =>
        have ht : leftRead o n = rightRead o n := by
            cases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ he) with
            | inl h =>
                rw [h]
                exact early_ties.2
            | inr h =>
                have hz : n = o := TreeN.le_antisymm
                    (TreeN.le_of_lt_succ (m := n) (n := o) h) (TreeN.zero_le n)
                rw [hz]
                exact early_ties.1
        exact False.elim (swap_fixed_no_lock _ _ _ ht (reserve_nonnegative o n) hl)
    · exact fun hn => Or.inr (right_after_two n hn)

theorem every_split (n : TreeN) (hn : TreeN.PathLE (s TreeN.one) n)
        (i j : F) (hi : 𝟘 ≤ i) (hj : 𝟘 ≤ j) (he : i + j = reserve o n) :
        leftRead o n + i < rightRead o n + j := by
    have hi' := TreeR.add_le_add_left i hj
    rw [add_zero, he] at hi'
    have hj' := TreeR.add_le_add_left (rightRead o n) hj
    rw [add_zero] at hj'
    exact TreeR.lt_of_lt_of_le
        (TreeR.lt_of_le_of_lt (TreeR.add_le_add_left (leftRead o n) hi')
            (right_after_two n hn)) hj'

theorem cubic_binary (i j : F) (hi : 𝟘 ≤ i) (hj : 𝟘 ≤ j)
        (he : i + j = reserve o (cubicWindow o)) :
        leftRead o (cubicWindow o) + i < rightRead o (cubicWindow o) + j :=
    every_split (cubicWindow o)
        (TreeN.le_add (s TreeN.one) (s (s (s TreeN.one)) + s (s TreeN.one))) i j hi hj he

end CNNA.PaperB.BinaryMajority
