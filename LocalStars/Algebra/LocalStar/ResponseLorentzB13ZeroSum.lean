module

public import LocalStar.ResponseLorentzB13Carrier

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13z_uv_sum_zero (i j : Child four) :
    sumV four (fun u => uv i j u) = 𝟘 := by
  change (𝟘 : QStar) +
    sumC four (fun k => delta i 𝟙 k + -delta j 𝟙 k) = 𝟘
  rw [sumC_sub, sumC_delta, sumC_delta, add_neg_cancel, zero_add]

theorem b13z_longitudinal_sum_zero :
    sumV four b13c_longitudinal = 𝟘 := by
  change sumV four (fun u =>
    sumV four (fun w => Qfull u w * incVec q1 w)) = 𝟘
  rw [sumV_swap]
  exact sumV_eq_zero (fun w => by
    rw [sumV_mul_right, Qfull_doubleZero.2 w, zero_mul])

theorem b13z_transverse_1_sum_zero :
    sumV four b13c_transverse_1 = 𝟘 := by
  change sumV four (fun u =>
    hf * (uv q1 q3 u + uv q2 q4 u)) = 𝟘
  rw [sumV_mul_left, sumV_add,
    b13z_uv_sum_zero, b13z_uv_sum_zero, add_zero, mul_zero]

theorem b13z_transverse_2_sum_zero :
    sumV four b13c_transverse_2 = 𝟘 := by
  change sumV four (fun u =>
    hf * (uv q1 q2 u + uv q3 q4 u)) = 𝟘
  rw [sumV_mul_left, sumV_add,
    b13z_uv_sum_zero, b13z_uv_sum_zero, add_zero, mul_zero]

theorem b13z_transverse_3_sum_zero :
    sumV four b13c_transverse_3 = 𝟘 := by
  change sumV four (fun u =>
    hf * (uv q1 q2 u + uv q4 q3 u)) = 𝟘
  rw [sumV_mul_left, sumV_add,
    b13z_uv_sum_zero, b13z_uv_sum_zero, add_zero, mul_zero]

end PLie
end LocalStar
