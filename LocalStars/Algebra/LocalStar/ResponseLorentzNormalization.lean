module

public import LocalStar.ResponseLorentzLeafEntries

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

def b12gFour : QStar := (𝟙 + 𝟙) * (𝟙 + 𝟙)
def b12gEight : QStar := (𝟙 + 𝟙) * b12gFour

def b12gFourP : PE := b12dTwoP * b12dTwoP
def b12gEightP : PE := b12dTwoP * b12gFourP

theorem b12g_four_mul_quarter : b12gFour * a3Quarter = 𝟙 := by
  have hd : (𝟙 + 𝟙) * a3Quarter = a3Quarter + a3Quarter := by
    rw [right_distrib, one_mul]
  calc
    b12gFour * a3Quarter =
        (𝟙 + 𝟙) * ((𝟙 + 𝟙) * a3Quarter) := mul_assoc _ _ _
    _ = (𝟙 + 𝟙) * (a3Quarter + a3Quarter) := by rw [hd]
    _ = (𝟙 + 𝟙) * hf := by rw [a3Quarter_add_self]
    _ = 𝟙 := two_hf

theorem b12g_eight_mul_quarter :
    b12gEight * a3Quarter = 𝟙 + 𝟙 := by
  unfold b12gEight
  rw [mul_assoc, b12g_four_mul_quarter, mul_one]

theorem b12g_coeff_cert :
    polyCheck
      (b12gEightP *
        (((PE.one + vv i1) * vv i0) +
          -(vv i1 + b12dTwoP * (vv i1 * vv i1))))
      ((b12dTenP * vv i0 + -b12dThreeP) +
        ((b12gFourP * vv i1 + -PE.one) *
          ((b12dTwoP * vv i0 + -(b12gFourP * vv i1)) + -b12dThreeP))) = true := by
  decide +kernel

theorem b12g_coefficient_normalized (d : QStar) :
    b12gEight *
      (((𝟙 + a3Quarter) * d) +
        -(a3Quarter + (𝟙 + 𝟙) * (a3Quarter * a3Quarter))) =
      b12dTen * d + -b12dThree := by
  have h := polyCheck_sound (lookup [d, a3Quarter]) b12g_coeff_cert
  change
    b12gEight *
        (((𝟙 + a3Quarter) * d) +
          -(a3Quarter + (𝟙 + 𝟙) * (a3Quarter * a3Quarter))) =
      (b12dTen * d + -b12dThree) +
        ((b12gFour * a3Quarter + -𝟙) *
          (((𝟙 + 𝟙) * d + -(b12gFour * a3Quarter)) + -b12dThree)) at h
  rw [b12g_four_mul_quarter, add_neg_cancel, zero_mul, add_zero] at h
  exact h

theorem b12g_normalized_leaf_formula (G : Op four)
    (i j : Child four) (hG : FullLie.DoubleZero G) :
    b12gEight *
      (opMul (singletonMixed i) G (LV.leaf j) (LV.leaf j)) =
      (𝟙 + 𝟙) * G (LV.leaf i) (LV.leaf j) +
        (b12dTen * delta i 𝟙 j + -b12dThree) * b12fColumnSum G j := by
  rw [b12f_diag_leaf_formula G i j hG]
  change
    b12gEight *
      (a3Quarter * G (LV.leaf i) (LV.leaf j) +
        b12fCoeff i j * b12fColumnSum G j) = _
  calc
    _ = (b12gEight * a3Quarter) * G (LV.leaf i) (LV.leaf j) +
        (b12gEight * b12fCoeff i j) * b12fColumnSum G j := by
      rw [left_distrib, ← mul_assoc, ← mul_assoc]
    _ = (𝟙 + 𝟙) * G (LV.leaf i) (LV.leaf j) +
        (b12dTen * delta i 𝟙 j + -b12dThree) * b12fColumnSum G j := by
      rw [b12g_eight_mul_quarter]
      change
        (𝟙 + 𝟙) * G (LV.leaf i) (LV.leaf j) +
          (b12gEight *
            (((𝟙 + a3Quarter) * delta i 𝟙 j) +
              -(a3Quarter + (𝟙 + 𝟙) * (a3Quarter * a3Quarter)))) *
            b12fColumnSum G j = _
      rw [b12g_coefficient_normalized]

theorem b12g_invariant_normalized (G : Op four)
    (hG : FullLie.DoubleZero G) (hSG : IsSymm G)
    (hInv : b12Invariant G) (i j : Child four) :
    (𝟙 + 𝟙) * G (LV.leaf i) (LV.leaf j) +
      (b12dTen * delta i 𝟙 j + -b12dThree) * b12fColumnSum G j = 𝟘 := by
  have h := b12e_invariant_diag_mul_zero G hSG hInv i (LV.leaf j)
  have he :
      b12gEight * opMul (singletonMixed i) G (LV.leaf j) (LV.leaf j) =
        b12gEight * (𝟘 : QStar) :=
    congrArg (fun x : QStar => b12gEight * x) h
  rw [b12g_normalized_leaf_formula G i j hG, mul_zero] at he
  exact he

theorem b12g_offdiag_relation (G : Op four)
    (hG : FullLie.DoubleZero G) (hSG : IsSymm G)
    (hInv : b12Invariant G) (i j : Child four) (hij : i ≠ j) :
    (𝟙 + 𝟙) * G (LV.leaf i) (LV.leaf j) =
      b12dThree * b12fColumnSum G j := by
  have h := b12g_invariant_normalized G hG hSG hInv i j
  rw [delta_ne 𝟙 (fun e => hij e.symm), mul_zero, zero_add, neg_mul] at h
  exact eq_of_add_neg_eq_zero h

theorem b12g_diagonal_relation (G : Op four)
    (hG : FullLie.DoubleZero G) (hSG : IsSymm G)
    (hInv : b12Invariant G) (j : Child four) :
    (𝟙 + 𝟙) * G (LV.leaf j) (LV.leaf j) =
      -(b12dSeven * b12fColumnSum G j) := by
  have h := b12g_invariant_normalized G hG hSG hInv j j
  rw [delta_self, mul_one] at h
  have ht : b12dTen + -b12dThree = b12dSeven := by
    unfold b12dTen
    rw [add_assoc, add_neg_cancel, add_zero]
  rw [ht] at h
  exact add_eq_zero_iff_eq_neg h

theorem b12g_three_ne_zero : b12dThree ≠ 𝟘 := by
  have h2 : (𝟘 : QStar) < 𝟙 + 𝟙 :=
    lt_trans zero_lt_one (lt_add_of_pos_right zero_lt_one)
  have h3 : (𝟘 : QStar) < b12dThree :=
    lt_trans h2 (lt_add_of_pos_right zero_lt_one)
  exact ne_zero_of_pos h3

theorem b12g_column_sums_equal (G : Op four)
    (hG : FullLie.DoubleZero G) (hSG : IsSymm G)
    (hInv : b12Invariant G) (i j : Child four) :
    b12fColumnSum G i = b12fColumnSum G j := by
  cases Child.decEq i j with
  | isTrue h =>
      subst j
      rfl
  | isFalse hij =>
      have hji := b12g_offdiag_relation G hG hSG hInv j i (fun e => hij e.symm)
      have hij' := b12g_offdiag_relation G hG hSG hInv i j hij
      have he : b12dThree * b12fColumnSum G i =
          b12dThree * b12fColumnSum G j := by
        calc
          _ = (𝟙 + 𝟙) * G (LV.leaf j) (LV.leaf i) := hji.symm
          _ = (𝟙 + 𝟙) * G (LV.leaf i) (LV.leaf j) := by rw [hSG (LV.leaf j) (LV.leaf i)]
          _ = b12dThree * b12fColumnSum G j := hij'
      exact mul_left_cancel' b12g_three_ne_zero he


theorem b12g_normalization_relation (G : Op four)
    (hG : FullLie.DoubleZero G) (hSG : IsSymm G)
    (hInv : b12Invariant G) :
    (𝟙 + 𝟙) * b12bNormalization G =
      b12dTen * b12fColumnSum G q1 := by
  have h21 := b12g_offdiag_relation G hG hSG hInv q2 q1 (fun e => q12 e.symm)
  have h12 : (𝟙 + 𝟙) * G (LV.leaf q1) (LV.leaf q2) =
      b12dThree * b12fColumnSum G q1 := by
    rw [hSG (LV.leaf q1) (LV.leaf q2)]
    exact h21
  have h11 := b12g_diagonal_relation G hG hSG hInv q1
  calc
    (𝟙 + 𝟙) * b12bNormalization G =
        (𝟙 + 𝟙) * G (LV.leaf q1) (LV.leaf q2) +
          -((𝟙 + 𝟙) * G (LV.leaf q1) (LV.leaf q1)) := by
      unfold b12bNormalization
      rw [left_distrib, mul_neg]
    _ = b12dThree * b12fColumnSum G q1 +
          -(-(b12dSeven * b12fColumnSum G q1)) := by
      rw [h12, h11]
    _ = b12dTen * b12fColumnSum G q1 := by
      rw [neg_neg, ← right_distrib]
      change (b12dThree + b12dSeven) * b12fColumnSum G q1 =
        b12dTen * b12fColumnSum G q1
      rw [add_comm b12dThree b12dSeven]
      rfl

end PLie
end LocalStar
