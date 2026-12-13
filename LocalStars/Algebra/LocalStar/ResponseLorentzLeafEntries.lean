module

public import LocalStar.ResponseLorentzDiagonalSymmetry

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

def b12fColumnSum (G : Op four) (j : Child four) : QStar :=
  sumC four (fun k => G (LV.leaf k) (LV.leaf j))

theorem b12f_mixed_leaf_leaf (i j k : Child four) :
    singletonMixed i (LV.leaf j) (LV.leaf k) =
      (delta i 𝟙 j + -a3Quarter) * a3Quarter +
        a3Quarter * (delta i 𝟙 k + -a3Quarter) := by
  rw [b12e_singletonMixed_outer i]
  change a3ProjectedInc i (LV.leaf j) * act Qfull (incVec i) (LV.leaf k) +
      act Qfull (incVec i) (LV.leaf j) * a3ProjectedInc i (LV.leaf k) = _
  rw [a3_projectedInc_leaf, a3_projectedInc_leaf, qInc_leaf, qInc_leaf] <;> rfl

theorem b12f_mixed_leaf_center (i j : Child four) :
    singletonMixed i (LV.leaf j) LV.center =
      (delta i 𝟙 j + -a3Quarter) * (-𝟙) + a3Quarter * 𝟘 := by
  rw [b12e_singletonMixed_outer i]
  change a3ProjectedInc i (LV.leaf j) * act Qfull (incVec i) LV.center +
      act Qfull (incVec i) (LV.leaf j) * a3ProjectedInc i LV.center = _
  rw [a3_projectedInc_leaf, a3_projectedInc_center, qInc_center, qInc_leaf] <;> rfl

theorem b12f_diag_entry_expanded (G : Op four)
    (i j : Child four) (hG : FullLie.DoubleZero G) :
    opMul (singletonMixed i) G (LV.leaf j) (LV.leaf j) =
      (((delta i 𝟙 j + -a3Quarter) * (-𝟙) + a3Quarter * 𝟘) *
          (-b12fColumnSum G j)) +
        sumC four (fun k =>
          ((delta i 𝟙 j + -a3Quarter) * a3Quarter +
              a3Quarter * (delta i 𝟙 k + -a3Quarter)) *
            G (LV.leaf k) (LV.leaf j)) := by
  have hc := FullLie.colZero_center_leaf hG.2 j
  change G LV.center (LV.leaf j) = -b12fColumnSum G j at hc
  change sumV four (fun v =>
    singletonMixed i (LV.leaf j) v * G v (LV.leaf j)) = _
  rw [sumV_eq, hc, b12f_mixed_leaf_center]
  rw [sumC_congr (fun k => by rw [b12f_mixed_leaf_leaf])]

def b12fCoeff (i j : Child four) : QStar :=
  (𝟙 + a3Quarter) * delta i 𝟙 j +
    -(a3Quarter + (𝟙 + 𝟙) * (a3Quarter * a3Quarter))

theorem b12f_sum_term_cert :
    polyCheck
      (((vv i0 + -vv i2) * vv i2 + vv i2 * (vv i1 + -vv i2)) * vv i3)
      (((vv i0 * vv i2 + -((vv i2 * vv i2) + (vv i2 * vv i2))) * vv i3) +
        vv i2 * (vv i1 * vv i3)) = true := by
  decide +kernel

theorem b12f_collect_cert :
    polyCheck
      ((((vv i0 + -vv i1) * (-PE.one) + vv i1 * PE.zero) * (-vv i3)) +
        ((vv i0 * vv i1 + -((vv i1 * vv i1) + (vv i1 * vv i1))) * vv i3 +
          vv i1 * vv i2))
      (vv i1 * vv i2 +
        (((PE.one + vv i1) * vv i0 +
          -(vv i1 + (PE.one + PE.one) * (vv i1 * vv i1))) * vv i3)) = true := by
  decide +kernel

theorem b12f_diag_leaf_formula (G : Op four)
    (i j : Child four) (hG : FullLie.DoubleZero G) :
    opMul (singletonMixed i) G (LV.leaf j) (LV.leaf j) =
      a3Quarter * G (LV.leaf i) (LV.leaf j) +
        b12fCoeff i j * b12fColumnSum G j := by
  have hs :
      sumC four (fun k =>
        ((delta i 𝟙 j + -a3Quarter) * a3Quarter +
          a3Quarter * (delta i 𝟙 k + -a3Quarter)) *
          G (LV.leaf k) (LV.leaf j)) =
        (delta i 𝟙 j * a3Quarter +
          -((a3Quarter * a3Quarter) + (a3Quarter * a3Quarter))) *
          b12fColumnSum G j +
          a3Quarter * G (LV.leaf i) (LV.leaf j) := by
    calc
      _ = sumC four (fun k =>
          (delta i 𝟙 j * a3Quarter +
            -((a3Quarter * a3Quarter) + (a3Quarter * a3Quarter))) *
              G (LV.leaf k) (LV.leaf j) +
            a3Quarter * (delta i 𝟙 k * G (LV.leaf k) (LV.leaf j))) := by
        apply sumC_congr
        intro k
        exact polyCheck_sound
          (lookup [delta i 𝟙 j, delta i 𝟙 k, a3Quarter,
            G (LV.leaf k) (LV.leaf j)]) b12f_sum_term_cert
      _ = sumC four (fun k =>
          (delta i 𝟙 j * a3Quarter +
            -((a3Quarter * a3Quarter) + (a3Quarter * a3Quarter))) *
              G (LV.leaf k) (LV.leaf j)) +
          sumC four (fun k =>
            a3Quarter * (delta i 𝟙 k * G (LV.leaf k) (LV.leaf j))) := by
        rw [sumC_add]
      _ = (delta i 𝟙 j * a3Quarter +
            -((a3Quarter * a3Quarter) + (a3Quarter * a3Quarter))) *
            b12fColumnSum G j +
          a3Quarter * sumC four (fun k =>
            delta i 𝟙 k * G (LV.leaf k) (LV.leaf j)) := by
        rw [sumC_mul_left, sumC_mul_left] <;> rfl
      _ = (delta i 𝟙 j * a3Quarter +
            -((a3Quarter * a3Quarter) + (a3Quarter * a3Quarter))) *
            b12fColumnSum G j +
          a3Quarter * G (LV.leaf i) (LV.leaf j) := by
        rw [sumC_delta_mul]
  rw [b12f_diag_entry_expanded G i j hG, hs]
  change
    ((delta i 𝟙 j + -a3Quarter) * (-𝟙) + a3Quarter * 𝟘) *
        (-b12fColumnSum G j) +
      ((delta i 𝟙 j * a3Quarter +
          -((a3Quarter * a3Quarter) + (a3Quarter * a3Quarter))) *
        b12fColumnSum G j +
        a3Quarter * G (LV.leaf i) (LV.leaf j)) =
      a3Quarter * G (LV.leaf i) (LV.leaf j) +
      (((𝟙 + a3Quarter) * delta i 𝟙 j +
          -(a3Quarter + (𝟙 + 𝟙) * (a3Quarter * a3Quarter))) *
        b12fColumnSum G j)
  exact polyCheck_sound
    (lookup [delta i 𝟙 j, a3Quarter,
      G (LV.leaf i) (LV.leaf j), b12fColumnSum G j]) b12f_collect_cert

theorem b12f_invariant_leaf_formula_zero (G : Op four)
    (hG : FullLie.DoubleZero G) (hSG : IsSymm G)
    (hInv : b12Invariant G) (i j : Child four) :
    a3Quarter * G (LV.leaf i) (LV.leaf j) +
      b12fCoeff i j * b12fColumnSum G j = 𝟘 := by
  rw [← b12f_diag_leaf_formula G i j hG]
  exact b12e_invariant_diag_mul_zero G hSG hInv i (LV.leaf j)

end PLie
end LocalStar
