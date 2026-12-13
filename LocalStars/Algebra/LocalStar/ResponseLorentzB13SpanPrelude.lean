module

public import LocalStar.ResponseLorentzB13GramIndependence

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b13hLeafSum (v : LV four → QStar) : QStar :=
  sumC four (fun i => v (LV.leaf i))

theorem b13h_zeroSum_center (v : LV four → QStar)
    (hz : sumV four v = 𝟘) :
    v LV.center = -b13hLeafSum v := by
  have he : v LV.center + b13hLeafSum v = 𝟘 := by
    simpa only [sumV_eq, b13hLeafSum] using hz
  calc
    v LV.center = v LV.center + 𝟘 := (add_zero _).symm
    _ = v LV.center + (b13hLeafSum v + -b13hLeafSum v) := by
      rw [add_neg_cancel]
    _ = (v LV.center + b13hLeafSum v) + -b13hLeafSum v :=
      (add_assoc _ _ _).symm
    _ = 𝟘 + -b13hLeafSum v := by rw [he]
    _ = -b13hLeafSum v := zero_add _

theorem b13h_basis_zeroSum (i : Child four) :
    sumV four (b13xBasis i) = 𝟘 := by
  rcases four_cases i with hi | hi | hi | hi
  · subst i
    rw [b13x_basis_q1]
    exact b13z_longitudinal_sum_zero
  · subst i
    rw [b13x_basis_q2]
    exact b13z_transverse_1_sum_zero
  · subst i
    rw [b13x_basis_q3]
    exact b13z_transverse_2_sum_zero
  · subst i
    rw [b13x_basis_q4]
    exact b13z_transverse_3_sum_zero

theorem b13h_combine_zeroSum (c : Child four → QStar) :
    sumV four (b13yCombine c) = 𝟘 := by
  change sumV four (fun u => sumC four (fun i => c i * b13xBasis i u)) = 𝟘
  calc
    sumV four (fun u => sumC four (fun i => c i * b13xBasis i u)) =
        sumC four (fun i => sumV four (fun u => c i * b13xBasis i u)) :=
      (sumC_sumV_swap (fun i u => c i * b13xBasis i u)).symm
    _ = sumC four (fun i => c i * sumV four (b13xBasis i)) := by
      apply sumC_congr
      intro i
      exact sumV_mul_left _ _
    _ = 𝟘 := by
      rw [sumC_eq_zero (fun i => by rw [b13h_basis_zeroSum i, mul_zero])]

def b13hCoeff (v : LV four → QStar) (i : Child four) : QStar :=
  if i = q1 then b13hLeafSum v
  else if i = q2 then
    hf * (v (LV.leaf q1) + v (LV.leaf q2) + -v (LV.leaf q3) + -v (LV.leaf q4))
  else if i = q3 then
    hf * (v (LV.leaf q1) + -v (LV.leaf q2) + v (LV.leaf q3) + -v (LV.leaf q4))
  else
    hf * (v (LV.leaf q1) + -v (LV.leaf q2) + -v (LV.leaf q3) + v (LV.leaf q4))

theorem b13h_coeff_q1 (v : LV four → QStar) :
    b13hCoeff v q1 = b13hLeafSum v := by rfl

theorem b13h_coeff_q2 (v : LV four → QStar) :
    b13hCoeff v q2 =
      hf * (v (LV.leaf q1) + v (LV.leaf q2) + -v (LV.leaf q3) + -v (LV.leaf q4)) := by rfl

theorem b13h_coeff_q3 (v : LV four → QStar) :
    b13hCoeff v q3 =
      hf * (v (LV.leaf q1) + -v (LV.leaf q2) + v (LV.leaf q3) + -v (LV.leaf q4)) := by rfl

theorem b13h_coeff_q4 (v : LV four → QStar) :
    b13hCoeff v q4 =
      hf * (v (LV.leaf q1) + -v (LV.leaf q2) + -v (LV.leaf q3) + v (LV.leaf q4)) := by rfl

end PLie
end LocalStar
