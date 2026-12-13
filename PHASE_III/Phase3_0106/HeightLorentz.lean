import LocalStar.ResponseLorentzB13GramMatrix
import RESEARCH_R237_GENESIS_DYNAMICS.R237_HeightResponse

open CSR CRing TField TOField FinSum
namespace LocalStar.PLie

abbrev cnnaHeightWeight : QStar := 𝟙+a3Quarter

def cnnaHeightCovector (x : LV four → QStar) : QStar :=
  a3Quarter*sumC four (fun i => x (LV.leaf i)) + -(x LV.center)

theorem cnna_height_covector_dual (x : LV four → QStar) :
    b13mGram x b13c_longitudinal = cnnaHeightCovector x := by
  rw [b13m_gram_eigen_pos _ _ b13g_J_longitudinal,b13m_pair_symm]
  change b13c_longitudinal LV.center * x LV.center +
    sumC four (fun i => b13c_longitudinal (LV.leaf i) * x (LV.leaf i)) = _
  rw [b13c_longitudinal_center,neg_mul,one_mul,
    sumC_congr (fun i => by rw [b13c_longitudinal_leaf]),sumC_mul_left,add_comm]
  rfl

theorem cnna_height_covector_dual_square :
    cnnaHeightCovector b13c_longitudinal = cnnaHeightWeight := by
  rw [← cnna_height_covector_dual,b13n_gram_longitudinal]

theorem cnna_height_covector_transverse :
    cnnaHeightCovector b13c_transverse_1 = 𝟘 ∧
      cnnaHeightCovector b13c_transverse_2 = 𝟘 ∧
      cnnaHeightCovector b13c_transverse_3 = 𝟘 := by
  rw [← cnna_height_covector_dual, ← cnna_height_covector_dual, ← cnna_height_covector_dual]
  exact ⟨b13k_gram_t1_longitudinal_zero,b13k_gram_t2_longitudinal_zero,b13k_gram_t3_longitudinal_zero⟩

def cnnaCenteredHeight : LV four → QStar :=
  fun i => inv cnnaHeightWeight*b13c_longitudinal i

theorem cnna_height_covector_weight_pos : (𝟘 : QStar) < cnnaHeightWeight := by
  change (𝟘 : QStar) < 𝟙+a3Quarter
  rw [a3Quarter_eq_hf_sq]
  exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_self_nonneg hf))

private theorem cnnaHeightWeight_ne_zero : cnnaHeightWeight ≠ 𝟘 :=
  ne_zero_of_pos cnna_height_covector_weight_pos

theorem cnna_centered_height_edge_unit (i : Child four) :
    cnnaCenteredHeight (LV.leaf i) + -(cnnaCenteredHeight LV.center) = 𝟙 := by
  unfold cnnaCenteredHeight
  rw [b13c_longitudinal_center,b13c_longitudinal_leaf, ← mul_neg,neg_neg, ← left_distrib,add_comm a3Quarter,
    TField.inv_mul_cancel' cnnaHeightWeight_ne_zero]

theorem cnna_centered_height_zero_sum :
    sumV four cnnaCenteredHeight = 𝟘 := by
  unfold cnnaCenteredHeight
  rw [sumV_mul_left,b13z_longitudinal_sum_zero,mul_zero]

theorem cnna_centered_height_sq :
    b13mGram cnnaCenteredHeight cnnaCenteredHeight = inv cnnaHeightWeight := by
  let c := inv cnnaHeightWeight
  have he : ∀ i, act b12RawForm cnnaCenteredHeight i = cnnaCenteredHeight i := by
    intro i
    change sumV four (fun j => b12RawForm i j*(c*b13c_longitudinal j)) = c*b13c_longitudinal i
    rw [sumV_congr (fun j => mul_left_comm (b12RawForm i j) c _),sumV_mul_left]
    exact congrArg (fun x : QStar => c*x) (b13g_J_longitudinal i)
  rw [b13m_gram_eigen_pos _ _ he]
  change sumV four (fun j => (c*b13c_longitudinal j)*(c*b13c_longitudinal j)) = c
  rw [sumV_congr (fun j => by rw [← mul_assoc, mul_right_comm c _ c, mul_assoc]),
      sumV_mul_left]
  change (c*c)*b13mPair b13c_longitudinal b13c_longitudinal = c
  rw [b13n_pair_longitudinal,mul_assoc]
  unfold c
  rw [TField.inv_mul_cancel' cnnaHeightWeight_ne_zero,mul_one]

theorem cnna_centered_height_sq_exact :
    b13mGram cnnaCenteredHeight cnnaCenteredHeight =
      b12gFour*inv (b12gFour+𝟙) := by
  rw [cnna_centered_height_sq]
  apply TField.mul_left_cancel' cnnaHeightWeight_ne_zero
  have hh : cnnaHeightWeight*b12gFour = b12gFour+𝟙 := by
    change (𝟙+a3Quarter)*b12gFour = _
    rw [mul_comm, left_distrib,mul_one,b12g_four_mul_quarter]
  have hpos : (𝟘 : QStar) < b12gFour+𝟙 := by
    unfold b12gFour
    rw [add_comm]
    exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_self_nonneg (𝟙+𝟙)))
  rw [TField.mul_inv_cancel' cnnaHeightWeight_ne_zero, ← mul_assoc,hh,
    TField.mul_inv_cancel' (ne_zero_of_pos hpos)]

theorem cnna_centered_height_timelike :
    (𝟘 : QStar) < b13mGram cnnaCenteredHeight cnnaCenteredHeight := by
  rw [cnna_centered_height_sq]
  exact inv_pos cnna_height_covector_weight_pos

end LocalStar.PLie

namespace LocalStar.Rootless

theorem cnna_height_response_null_forward (x y : OmegaNode TreeN.zero)
    (h : omegaDownSteps x y = TreeN.zero) :
    let H := omegaHeight TreeN.zero y + -omegaHeight TreeN.zero x
    let R := TreeZ.ofN (omegaComputedDistance x y)
    H*H + -(R*R) = 𝟘 := by
  dsimp only
  rw [r237_height_response_square_defect,h]
  change -((((𝟘 : TreeZ)*TreeZ.ofN (omegaUpSteps x y)+𝟘*TreeZ.ofN (omegaUpSteps x y))+
    (𝟘*TreeZ.ofN (omegaUpSteps x y)+𝟘*TreeZ.ofN (omegaUpSteps x y)))) = 𝟘
  simp only [zero_mul,add_zero,neg_zero]

theorem cnna_height_local_star_edge (v : OmegaNode TreeN.zero) (i : Child four) :
    omegaHeight TreeN.zero (omegaStep TreeN.zero v i.idx) = omegaHeight TreeN.zero v + TreeZ.oneZ ∧
    PLie.cnnaCenteredHeight (LV.leaf i) + -(PLie.cnnaCenteredHeight LV.center) = 𝟙 :=
  ⟨omegaHeight_step TreeN.zero v i.idx, PLie.cnna_centered_height_edge_unit i⟩

end LocalStar.Rootless

#print axioms LocalStar.PLie.cnna_height_covector_dual
#print axioms LocalStar.PLie.cnna_height_covector_dual_square
#print axioms LocalStar.PLie.cnna_height_covector_transverse
#print axioms LocalStar.PLie.cnna_centered_height_edge_unit
#print axioms LocalStar.PLie.cnna_centered_height_zero_sum
#print axioms LocalStar.PLie.cnna_centered_height_sq
#print axioms LocalStar.PLie.cnna_centered_height_sq_exact
#print axioms LocalStar.Rootless.cnna_height_response_null_forward
#print axioms LocalStar.PLie.cnna_height_covector_weight_pos
#print axioms LocalStar.PLie.cnna_centered_height_timelike
#print axioms LocalStar.Rootless.cnna_height_local_star_edge

#print axioms LocalStar.PLie.cnnaHeightWeight

#print axioms LocalStar.PLie.cnnaHeightCovector

#print axioms LocalStar.PLie.cnnaCenteredHeight
