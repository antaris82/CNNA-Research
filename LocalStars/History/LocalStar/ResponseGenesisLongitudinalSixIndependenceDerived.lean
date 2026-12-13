module

public import LocalStar.ResponseGenesisLongitudinalRemainingFactors

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

def aj13alpha (A : Child four → Bool) : QStar :=
  inv (card (K := QStar) four A) * inv (card (K := QStar) four A)

def aj13p : QStar :=
  aj13alpha b15Stage2 *
    (aj13alpha b15Stage4 * pair (sigR b15Stage2) (sigR b15Stage3))

def aj13q : QStar :=
  aj13alpha b15Stage2 *
    (aj13alpha b15Stage3 * pair (sigR b15Stage2) (sigR b15Stage2))

def aj13r : QStar :=
  aj13alpha b15Stage3 *
    (aj13alpha b15Stage4 * pair (sigR b15Stage3) (sigR b15Stage3))

def aj13s : QStar :=
  aj13alpha b15Stage2 *
    (aj13alpha b15Stage4 *
      -(pair (sigR b15Stage2) (sigR b15Stage4) +
        -pair (sigR b15Stage2) (sigR b15Stage3)))

def aj13t : QStar :=
  aj13alpha b15Stage2 *
    (aj13alpha b15Stage4 * -(pair (sigR b15Stage1) (sigR b15Stage3)))

theorem b23aj13_stage2_nonzero :
    card (K := QStar) four b15Stage2 ≠ 𝟘 :=
  card_ne_zero (K := QStar) (A := b15Stage2) (i := q1) rfl

theorem b23aj13_stage3_nonzero :
    card (K := QStar) four b15Stage3 ≠ 𝟘 :=
  card_ne_zero (K := QStar) (A := b15Stage3) (i := q1) rfl

theorem b23aj13_stage4_nonzero :
    card (K := QStar) four b15Stage4 ≠ 𝟘 :=
  card_ne_zero (K := QStar) (A := b15Stage4) (i := q4)
    (b15_stage4_full q4)

theorem b23aj13_stage2_succ_nonzero :
    card (K := QStar) four b15Stage2 + 𝟙 ≠ 𝟘 := by
  rw [← b23y_stage23_count]
  exact b23aj13_stage3_nonzero

theorem b23aj13_stage3_succ_nonzero :
    card (K := QStar) four b15Stage3 + 𝟙 ≠ 𝟘 := by
  have h : card (K := QStar) four b15Stage4 =
      card (K := QStar) four b15Stage3 + 𝟙 :=
    b23v_card_successor
  rw [← h]
  exact b23aj13_stage4_nonzero

theorem b23aj13_pair22_nonzero :
    pair (sigR b15Stage2) (sigR b15Stage2) ≠ 𝟘 := by
  rw [b23aj7_pair_22]
  exact TField.mul_ne_zero' b23aj13_stage2_nonzero
    b23aj13_stage2_succ_nonzero

theorem b23aj13_pair23_nonzero :
    pair (sigR b15Stage2) (sigR b15Stage3) ≠ 𝟘 := by
  rw [b23aj7_pair_23]
  exact TField.mul_ne_zero' b23aj13_stage2_nonzero
    b23aj13_stage3_succ_nonzero

theorem b23aj13_pair33_nonzero :
    pair (sigR b15Stage3) (sigR b15Stage3) ≠ 𝟘 := by
  rw [b23aj7_pair_33]
  exact TField.mul_ne_zero' b23aj13_stage3_nonzero
    b23aj13_stage3_succ_nonzero

theorem b23aj13_alpha_nonzero (A : Child four → Bool)
    (i : Child four) (hi : A i = true) : aj13alpha A ≠ 𝟘 := by
  have h : inv (card (K := QStar) four A) ≠ 𝟘 :=
    TOField.inv_ne_zero (card_ne_zero (K := QStar) (A := A) (i := i) hi)
  exact TField.mul_ne_zero' h h

theorem b23aj13_p_nonzero : aj13p ≠ 𝟘 := by
  exact TField.mul_ne_zero'
    (b23aj13_alpha_nonzero b15Stage2 q1 rfl)
    (TField.mul_ne_zero'
      (b23aj13_alpha_nonzero b15Stage4 q4 (b15_stage4_full q4))
      b23aj13_pair23_nonzero)

theorem b23aj13_q_nonzero : aj13q ≠ 𝟘 := by
  exact TField.mul_ne_zero'
    (b23aj13_alpha_nonzero b15Stage2 q1 rfl)
    (TField.mul_ne_zero'
      (b23aj13_alpha_nonzero b15Stage3 q3 rfl)
      b23aj13_pair22_nonzero)

theorem b23aj13_r_nonzero : aj13r ≠ 𝟘 := by
  exact TField.mul_ne_zero'
    (b23aj13_alpha_nonzero b15Stage3 q3 rfl)
    (TField.mul_ne_zero'
      (b23aj13_alpha_nonzero b15Stage4 q4 (b15_stage4_full q4))
      b23aj13_pair33_nonzero)

theorem b23aj13_add_cert :
    polyCheck
      ((vv i0 + vv i1) + -(vv i2 + vv i3))
      ((vv i0 + -vv i2) + (vv i1 + -vv i3)) = true := by
  decide +kernel

theorem b23aj13_mul_cert :
    polyCheck
      ((vv i0 * vv i1) + -(vv i0 * vv i2))
      (vv i0 * (vv i1 + -vv i2)) = true := by
  decide +kernel

theorem b23aj13_scalar_add (a b c d : QStar) :
    (a + b) + -(c + d) = (a + -c) + (b + -d) :=
  polyCheck_sound (lookup [a, b, c, d]) b23aj13_add_cert

theorem b23aj13_scalar_mul (a b c : QStar) :
    a * b + -(a * c) = a * (b + -c) :=
  polyCheck_sound (lookup [a, b, c]) b23aj13_mul_cert

def aj13Diff (i j k : Child four) (X : Op four) : QStar :=
  X (LV.leaf i) (LV.leaf k) + -X (LV.leaf j) (LV.leaf k)

theorem b23aj13_diff_add (i j k : Child four) (X Y : Op four) :
    aj13Diff i j k (opAdd X Y) =
      aj13Diff i j k X + aj13Diff i j k Y := by
  change (X (LV.leaf i) (LV.leaf k) + Y (LV.leaf i) (LV.leaf k)) +
    -(X (LV.leaf j) (LV.leaf k) + Y (LV.leaf j) (LV.leaf k)) =
    (X (LV.leaf i) (LV.leaf k) + -X (LV.leaf j) (LV.leaf k)) +
    (Y (LV.leaf i) (LV.leaf k) + -Y (LV.leaf j) (LV.leaf k))
  exact b23aj13_scalar_add _ _ _ _

theorem b23aj13_diff_smul (i j k : Child four) (a : QStar)
    (X : Op four) :
    aj13Diff i j k (opSmul a X) = a * aj13Diff i j k X := by
  change a * X (LV.leaf i) (LV.leaf k) +
    -(a * X (LV.leaf j) (LV.leaf k)) =
    a * (X (LV.leaf i) (LV.leaf k) + -X (LV.leaf j) (LV.leaf k))
  exact b23aj13_scalar_mul _ _ _

theorem b23aj13_eval14 (a b c d e f : QStar) :
    b23aj4F14_24 (b23aj4Six a b c d e f) = e * aj13p := by
  have hW12 : aj13Diff q1 q2 q4 b23ajW12 = 𝟘 := b23aj5_F14_W12_zero
  have hW23 : aj13Diff q1 q2 q4 b23ajW23 = 𝟘 := b23aj5_F14_W23_zero
  have hW34 : aj13Diff q1 q2 q4 b23ajW34 = 𝟘 := b23aj5_F14_W34_zero
  have hB12 : aj13Diff q1 q2 q4 b23aj2B12 = 𝟘 := b23aj9_F14_B12_zero
  have hB13 : aj13Diff q1 q2 q4 b23aj2B13 = aj13p :=
    b23aj12_B13_F14_factor
  have hB23 : aj13Diff q1 q2 q4 b23aj2B23 = 𝟘 := b23aj9_F14_B23_zero
  change aj13Diff q1 q2 q4 (b23aj4Six a b c d e f) = e * aj13p
  simp only [b23aj4Six, b23aj4First, b23aj4Second,
    b23aj13_diff_add, b23aj13_diff_smul,
    hW12, hW23, hW34, hB12, hB13, hB23,
    mul_zero, add_zero, zero_add]

theorem b23aj13_eval13 (a b c d e f : QStar) :
    b23aj4F13_23 (b23aj4Six a b c d e f) = d * aj13q + e * aj13s := by
  have hW12 : aj13Diff q1 q2 q3 b23ajW12 = 𝟘 := b23aj5_F13_W12_zero
  have hW23 : aj13Diff q1 q2 q3 b23ajW23 = 𝟘 := b23aj5_F13_W23_zero
  have hW34 : aj13Diff q1 q2 q3 b23ajW34 = 𝟘 := b23aj5_F13_W34_zero
  have hB12 : aj13Diff q1 q2 q3 b23aj2B12 = aj13q :=
    b23aj11_B12_F13_factor
  have hB13 : aj13Diff q1 q2 q3 b23aj2B13 = aj13s :=
    b23aj12_B13_F13_factor
  have hB23 : aj13Diff q1 q2 q3 b23aj2B23 = 𝟘 := b23aj9_F13_B23_zero
  change aj13Diff q1 q2 q3 (b23aj4Six a b c d e f) =
    d * aj13q + e * aj13s
  simp only [b23aj4Six, b23aj4First, b23aj4Second,
    b23aj13_diff_add, b23aj13_diff_smul,
    hW12, hW23, hW34, hB12, hB13, hB23,
    mul_zero, add_zero, zero_add]

theorem b23aj13_eval24 (a b c d e f : QStar) :
    b23aj4F24_34 (b23aj4Six a b c d e f) = e * aj13t + f * aj13r := by
  have hW12 : aj13Diff q2 q3 q4 b23ajW12 = 𝟘 := b23aj5_F24_W12_zero
  have hW23 : aj13Diff q2 q3 q4 b23ajW23 = 𝟘 := b23aj5_F24_W23_zero
  have hW34 : aj13Diff q2 q3 q4 b23ajW34 = 𝟘 := b23aj5_F24_W34_zero
  have hB12 : aj13Diff q2 q3 q4 b23aj2B12 = 𝟘 := b23aj9_F24_B12_zero
  have hB13 : aj13Diff q2 q3 q4 b23aj2B13 = aj13t :=
    b23aj12_B13_F24_factor
  have hB23 : aj13Diff q2 q3 q4 b23aj2B23 = aj13r :=
    b23aj12_B23_F24_factor
  change aj13Diff q2 q3 q4 (b23aj4Six a b c d e f) =
    e * aj13t + f * aj13r
  simp only [b23aj4Six, b23aj4First, b23aj4Second,
    b23aj13_diff_add, b23aj13_diff_smul,
    hW12, hW23, hW34, hB12, hB13, hB23,
    mul_zero, add_zero, zero_add]

theorem b23aj13_six_independent (a b c d e f : QStar)
    (h : b23aj4Six a b c d e f = (opZero : Op four)) :
    a = 𝟘 ∧ b = 𝟘 ∧ c = 𝟘 ∧ d = 𝟘 ∧ e = 𝟘 ∧ f = 𝟘 := by
  exact b23aj4_six_independent_of_triangular_evaluations
    a b c d e f aj13p aj13q aj13r aj13s aj13t
    b23aj13_p_nonzero b23aj13_q_nonzero b23aj13_r_nonzero
    (b23aj13_eval14 a b c d e f)
    (b23aj13_eval13 a b c d e f)
    (b23aj13_eval24 a b c d e f) h

end PLie
end LocalStar
