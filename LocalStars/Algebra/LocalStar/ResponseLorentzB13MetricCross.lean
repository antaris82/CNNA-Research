module

public import LocalStar.ResponseLorentzB13MetricPair

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b13k_longitudinal_pair_zero (t : LV four → QStar)
    (hc : t LV.center = 𝟘) (hz : sumV four t = 𝟘) :
    b13mPair b13c_longitudinal t = 𝟘 := by
  have hleaf : sumC four (fun i => t (LV.leaf i)) = 𝟘 := by
    change t LV.center + sumC four (fun i => t (LV.leaf i)) = 𝟘 at hz
    rw [hc, zero_add] at hz
    exact hz
  change b13c_longitudinal LV.center * t LV.center +
    sumC four (fun i => b13c_longitudinal (LV.leaf i) * t (LV.leaf i)) = 𝟘
  rw [hc, mul_zero, zero_add]
  rw [sumC_congr (fun i => by rw [b13c_longitudinal_leaf])]
  rw [sumC_mul_left, hleaf, mul_zero]

theorem b13k_pair_longitudinal_t1_zero :
    b13mPair b13c_longitudinal b13c_transverse_1 = 𝟘 :=
  b13k_longitudinal_pair_zero b13c_transverse_1
    (by change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
        rw [add_zero, mul_zero])
    b13z_transverse_1_sum_zero

theorem b13k_pair_longitudinal_t2_zero :
    b13mPair b13c_longitudinal b13c_transverse_2 = 𝟘 :=
  b13k_longitudinal_pair_zero b13c_transverse_2
    (by change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
        rw [add_zero, mul_zero])
    b13z_transverse_2_sum_zero

theorem b13k_pair_longitudinal_t3_zero :
    b13mPair b13c_longitudinal b13c_transverse_3 = 𝟘 :=
  b13k_longitudinal_pair_zero b13c_transverse_3
    (by change hf * ((𝟘 : QStar) + 𝟘) = 𝟘
        rw [add_zero, mul_zero])
    b13z_transverse_3_sum_zero

theorem b13k_gram_longitudinal_t1_zero :
    b13mGram b13c_longitudinal b13c_transverse_1 = 𝟘 := by
  calc
    _ = -b13mPair b13c_longitudinal b13c_transverse_1 :=
      b13m_gram_eigen_neg _ _ b13g_J_transverse_1
    _ = 𝟘 := by rw [b13k_pair_longitudinal_t1_zero, neg_zero]

theorem b13k_gram_longitudinal_t2_zero :
    b13mGram b13c_longitudinal b13c_transverse_2 = 𝟘 := by
  calc
    _ = -b13mPair b13c_longitudinal b13c_transverse_2 :=
      b13m_gram_eigen_neg _ _ b13g_J_transverse_2
    _ = 𝟘 := by rw [b13k_pair_longitudinal_t2_zero, neg_zero]

theorem b13k_gram_longitudinal_t3_zero :
    b13mGram b13c_longitudinal b13c_transverse_3 = 𝟘 := by
  calc
    _ = -b13mPair b13c_longitudinal b13c_transverse_3 :=
      b13m_gram_eigen_neg _ _ b13g_J_transverse_3
    _ = 𝟘 := by rw [b13k_pair_longitudinal_t3_zero, neg_zero]

theorem b13k_gram_t1_longitudinal_zero :
    b13mGram b13c_transverse_1 b13c_longitudinal = 𝟘 := by
  calc
    _ = b13mPair b13c_transverse_1 b13c_longitudinal :=
      b13m_gram_eigen_pos _ _ b13g_J_longitudinal
    _ = b13mPair b13c_longitudinal b13c_transverse_1 :=
      b13m_pair_symm _ _
    _ = 𝟘 := b13k_pair_longitudinal_t1_zero

theorem b13k_gram_t2_longitudinal_zero :
    b13mGram b13c_transverse_2 b13c_longitudinal = 𝟘 := by
  calc
    _ = b13mPair b13c_transverse_2 b13c_longitudinal :=
      b13m_gram_eigen_pos _ _ b13g_J_longitudinal
    _ = b13mPair b13c_longitudinal b13c_transverse_2 :=
      b13m_pair_symm _ _
    _ = 𝟘 := b13k_pair_longitudinal_t2_zero

theorem b13k_gram_t3_longitudinal_zero :
    b13mGram b13c_transverse_3 b13c_longitudinal = 𝟘 := by
  calc
    _ = b13mPair b13c_transverse_3 b13c_longitudinal :=
      b13m_gram_eigen_pos _ _ b13g_J_longitudinal
    _ = b13mPair b13c_longitudinal b13c_transverse_3 :=
      b13m_pair_symm _ _
    _ = 𝟘 := b13k_pair_longitudinal_t3_zero

end PLie
end LocalStar
