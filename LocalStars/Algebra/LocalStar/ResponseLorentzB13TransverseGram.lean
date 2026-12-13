module

public import LocalStar.ResponseLorentzB13TransverseCoordinates

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

theorem b13w_pair_expand (x y : LV four → QStar)
    (hx : x LV.center = 𝟘) :
    b13mPair x y =
      (((𝟘 + x (LV.leaf q1) * y (LV.leaf q1)) +
        x (LV.leaf q2) * y (LV.leaf q2)) +
        x (LV.leaf q3) * y (LV.leaf q3)) +
        x (LV.leaf q4) * y (LV.leaf q4) := by
  unfold b13mPair
  rw [sumV_eq, sum4, hx, zero_mul, zero_add]

theorem b13w_center_t1 : b13c_transverse_1 LV.center = 𝟘 := by
  change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
  rw [add_zero, mul_zero]

theorem b13w_center_t2 : b13c_transverse_2 LV.center = 𝟘 := by
  change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
  rw [add_zero, mul_zero]

theorem b13w_center_t3 : b13c_transverse_3 LV.center = 𝟘 := by
  change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
  rw [add_zero, mul_zero]

theorem b13w_pair_cert_11 :
    polyCheck ((((PE.zero + (vv i0 * vv i0)) + (vv i0 * vv i0)) + (-vv i0 * -vv i0)) + (-vv i0 * -vv i0)) (((PE.one + PE.one) * vv i0) * ((PE.one + PE.one) * vv i0)) = true := by
  decide +kernel

theorem b13w_pair_11 :
    b13mPair b13c_transverse_1 b13c_transverse_1 = 𝟙 := by
  rw [b13w_pair_expand _ _ b13w_center_t1]
  simp only [b13t_transverse_1_leaf_1, b13t_transverse_1_leaf_2, b13t_transverse_1_leaf_3, b13t_transverse_1_leaf_4]
  have h := polyCheck_sound (lookup [hf]) b13w_pair_cert_11
  change ((((𝟘 + (hf * hf)) + (hf * hf)) + (-hf * -hf)) + (-hf * -hf)) = (((𝟙 + 𝟙) * hf) * ((𝟙 + 𝟙) * hf)) at h
  rw [two_hf, one_mul] at h
  exact h

theorem b13w_pair_cert_12 :
    polyCheck ((((PE.zero + (vv i0 * vv i0)) + (vv i0 * -vv i0)) + (-vv i0 * vv i0)) + (-vv i0 * -vv i0)) PE.zero = true := by
  decide +kernel

theorem b13w_pair_12 :
    b13mPair b13c_transverse_1 b13c_transverse_2 = 𝟘 := by
  rw [b13w_pair_expand _ _ b13w_center_t1]
  simp only [b13t_transverse_1_leaf_1, b13t_transverse_1_leaf_2, b13t_transverse_1_leaf_3, b13t_transverse_1_leaf_4, b13t_transverse_2_leaf_1, b13t_transverse_2_leaf_2, b13t_transverse_2_leaf_3, b13t_transverse_2_leaf_4]
  have h := polyCheck_sound (lookup [hf]) b13w_pair_cert_12
  change ((((𝟘 + (hf * hf)) + (hf * -hf)) + (-hf * hf)) + (-hf * -hf)) = 𝟘 at h
  exact h

theorem b13w_pair_cert_13 :
    polyCheck ((((PE.zero + (vv i0 * vv i0)) + (vv i0 * -vv i0)) + (-vv i0 * -vv i0)) + (-vv i0 * vv i0)) PE.zero = true := by
  decide +kernel

theorem b13w_pair_13 :
    b13mPair b13c_transverse_1 b13c_transverse_3 = 𝟘 := by
  rw [b13w_pair_expand _ _ b13w_center_t1]
  simp only [b13t_transverse_1_leaf_1, b13t_transverse_1_leaf_2, b13t_transverse_1_leaf_3, b13t_transverse_1_leaf_4, b13t_transverse_3_leaf_1, b13t_transverse_3_leaf_2, b13t_transverse_3_leaf_3, b13t_transverse_3_leaf_4]
  have h := polyCheck_sound (lookup [hf]) b13w_pair_cert_13
  change ((((𝟘 + (hf * hf)) + (hf * -hf)) + (-hf * -hf)) + (-hf * hf)) = 𝟘 at h
  exact h

theorem b13w_pair_cert_22 :
    polyCheck ((((PE.zero + (vv i0 * vv i0)) + (-vv i0 * -vv i0)) + (vv i0 * vv i0)) + (-vv i0 * -vv i0)) (((PE.one + PE.one) * vv i0) * ((PE.one + PE.one) * vv i0)) = true := by
  decide +kernel

theorem b13w_pair_22 :
    b13mPair b13c_transverse_2 b13c_transverse_2 = 𝟙 := by
  rw [b13w_pair_expand _ _ b13w_center_t2]
  simp only [b13t_transverse_2_leaf_1, b13t_transverse_2_leaf_2, b13t_transverse_2_leaf_3, b13t_transverse_2_leaf_4]
  have h := polyCheck_sound (lookup [hf]) b13w_pair_cert_22
  change ((((𝟘 + (hf * hf)) + (-hf * -hf)) + (hf * hf)) + (-hf * -hf)) = (((𝟙 + 𝟙) * hf) * ((𝟙 + 𝟙) * hf)) at h
  rw [two_hf, one_mul] at h
  exact h

theorem b13w_pair_cert_23 :
    polyCheck ((((PE.zero + (vv i0 * vv i0)) + (-vv i0 * -vv i0)) + (vv i0 * -vv i0)) + (-vv i0 * vv i0)) PE.zero = true := by
  decide +kernel

theorem b13w_pair_23 :
    b13mPair b13c_transverse_2 b13c_transverse_3 = 𝟘 := by
  rw [b13w_pair_expand _ _ b13w_center_t2]
  simp only [b13t_transverse_2_leaf_1, b13t_transverse_2_leaf_2, b13t_transverse_2_leaf_3, b13t_transverse_2_leaf_4, b13t_transverse_3_leaf_1, b13t_transverse_3_leaf_2, b13t_transverse_3_leaf_3, b13t_transverse_3_leaf_4]
  have h := polyCheck_sound (lookup [hf]) b13w_pair_cert_23
  change ((((𝟘 + (hf * hf)) + (-hf * -hf)) + (hf * -hf)) + (-hf * hf)) = 𝟘 at h
  exact h

theorem b13w_pair_cert_33 :
    polyCheck ((((PE.zero + (vv i0 * vv i0)) + (-vv i0 * -vv i0)) + (-vv i0 * -vv i0)) + (vv i0 * vv i0)) (((PE.one + PE.one) * vv i0) * ((PE.one + PE.one) * vv i0)) = true := by
  decide +kernel

theorem b13w_pair_33 :
    b13mPair b13c_transverse_3 b13c_transverse_3 = 𝟙 := by
  rw [b13w_pair_expand _ _ b13w_center_t3]
  simp only [b13t_transverse_3_leaf_1, b13t_transverse_3_leaf_2, b13t_transverse_3_leaf_3, b13t_transverse_3_leaf_4]
  have h := polyCheck_sound (lookup [hf]) b13w_pair_cert_33
  change ((((𝟘 + (hf * hf)) + (-hf * -hf)) + (-hf * -hf)) + (hf * hf)) = (((𝟙 + 𝟙) * hf) * ((𝟙 + 𝟙) * hf)) at h
  rw [two_hf, one_mul] at h
  exact h

theorem b13w_pair_21 :
    b13mPair b13c_transverse_2 b13c_transverse_1 = 𝟘 := by
  rw [b13m_pair_symm]
  exact b13w_pair_12

theorem b13w_pair_31 :
    b13mPair b13c_transverse_3 b13c_transverse_1 = 𝟘 := by
  rw [b13m_pair_symm]
  exact b13w_pair_13

theorem b13w_pair_32 :
    b13mPair b13c_transverse_3 b13c_transverse_2 = 𝟘 := by
  rw [b13m_pair_symm]
  exact b13w_pair_23

theorem b13w_gram_11 :
    b13mGram b13c_transverse_1 b13c_transverse_1 = -𝟙 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_1, b13w_pair_11]

theorem b13w_gram_12 :
    b13mGram b13c_transverse_1 b13c_transverse_2 = 𝟘 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_2, b13w_pair_12] <;> exact neg_zero

theorem b13w_gram_13 :
    b13mGram b13c_transverse_1 b13c_transverse_3 = 𝟘 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_3, b13w_pair_13] <;> exact neg_zero

theorem b13w_gram_21 :
    b13mGram b13c_transverse_2 b13c_transverse_1 = 𝟘 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_1, b13w_pair_21] <;> exact neg_zero

theorem b13w_gram_22 :
    b13mGram b13c_transverse_2 b13c_transverse_2 = -𝟙 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_2, b13w_pair_22]

theorem b13w_gram_23 :
    b13mGram b13c_transverse_2 b13c_transverse_3 = 𝟘 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_3, b13w_pair_23] <;> exact neg_zero

theorem b13w_gram_31 :
    b13mGram b13c_transverse_3 b13c_transverse_1 = 𝟘 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_1, b13w_pair_31] <;> exact neg_zero

theorem b13w_gram_32 :
    b13mGram b13c_transverse_3 b13c_transverse_2 = 𝟘 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_2, b13w_pair_32] <;> exact neg_zero

theorem b13w_gram_33 :
    b13mGram b13c_transverse_3 b13c_transverse_3 = -𝟙 := by
  rw [b13m_gram_eigen_neg _ _ b13g_J_transverse_3, b13w_pair_33]

end PLie
end LocalStar
