module

public import LocalStar.ResponseLorentzB13MetricLongitudinal

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13t_transverse_1_leaf_1 :
    b13c_transverse_1 (LV.leaf q1) = hf := by
  change hf * ((𝟙 + -𝟘) + (𝟘 + -𝟘)) = hf
  simp only [neg_zero, add_zero, mul_one]

theorem b13t_transverse_1_leaf_2 :
    b13c_transverse_1 (LV.leaf q2) = hf := by
  change hf * ((𝟘 + -𝟘) + (𝟙 + -𝟘)) = hf
  simp only [neg_zero, add_zero, zero_add, mul_one]

theorem b13t_transverse_1_leaf_3 :
    b13c_transverse_1 (LV.leaf q3) = -hf := by
  change hf * ((𝟘 + -𝟙) + (𝟘 + -𝟘)) = -hf
  simp only [neg_zero, add_zero, zero_add, mul_one, mul_neg]

theorem b13t_transverse_1_leaf_4 :
    b13c_transverse_1 (LV.leaf q4) = -hf := by
  change hf * ((𝟘 + -𝟘) + (𝟘 + -𝟙)) = -hf
  simp only [neg_zero, add_zero, zero_add, mul_one, mul_neg]

theorem b13t_transverse_2_leaf_1 :
    b13c_transverse_2 (LV.leaf q1) = hf := by
  change hf * ((𝟙 + -𝟘) + (𝟘 + -𝟘)) = hf
  simp only [neg_zero, add_zero, mul_one]

theorem b13t_transverse_2_leaf_2 :
    b13c_transverse_2 (LV.leaf q2) = -hf := by
  change hf * ((𝟘 + -𝟙) + (𝟘 + -𝟘)) = -hf
  simp only [neg_zero, add_zero, zero_add, mul_one, mul_neg]

theorem b13t_transverse_2_leaf_3 :
    b13c_transverse_2 (LV.leaf q3) = hf := by
  change hf * ((𝟘 + -𝟘) + (𝟙 + -𝟘)) = hf
  simp only [neg_zero, add_zero, zero_add, mul_one]

theorem b13t_transverse_2_leaf_4 :
    b13c_transverse_2 (LV.leaf q4) = -hf := by
  change hf * ((𝟘 + -𝟘) + (𝟘 + -𝟙)) = -hf
  simp only [neg_zero, add_zero, zero_add, mul_one, mul_neg]

theorem b13t_transverse_3_leaf_1 :
    b13c_transverse_3 (LV.leaf q1) = hf := by
  change hf * ((𝟙 + -𝟘) + (𝟘 + -𝟘)) = hf
  simp only [neg_zero, add_zero, mul_one]

theorem b13t_transverse_3_leaf_2 :
    b13c_transverse_3 (LV.leaf q2) = -hf := by
  change hf * ((𝟘 + -𝟙) + (𝟘 + -𝟘)) = -hf
  simp only [neg_zero, add_zero, zero_add, mul_one, mul_neg]

theorem b13t_transverse_3_leaf_3 :
    b13c_transverse_3 (LV.leaf q3) = -hf := by
  change hf * ((𝟘 + -𝟘) + (𝟘 + -𝟙)) = -hf
  simp only [neg_zero, add_zero, zero_add, mul_one, mul_neg]

theorem b13t_transverse_3_leaf_4 :
    b13c_transverse_3 (LV.leaf q4) = hf := by
  change hf * ((𝟘 + -𝟘) + (𝟙 + -𝟘)) = hf
  simp only [neg_zero, add_zero, zero_add, mul_one]


end PLie
end LocalStar
