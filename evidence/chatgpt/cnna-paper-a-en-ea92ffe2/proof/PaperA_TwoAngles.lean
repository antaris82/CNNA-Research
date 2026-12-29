import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

open CSR CRing TField TOField

namespace LocalStar.Rootless.PaperA

set_option warningAsError true

theorem first_angle (b d : TreeN) :
    r249Lambda b d TreeN.one = r248CEnergy b d := by
  change (inv (r249P b)*inv (r249P b)*𝟘+𝟙)*r248CEnergy b d = _
  rw [mul_zero,zero_add,one_mul]

theorem second_angle (b d : TreeN) :
    r249Lambda b d (TreeN.succ TreeN.one) =
      (inv (r249P b)*inv (r249P b)+𝟙)*r249Lambda b d TreeN.one := by
  rw [first_angle]
  change ((inv (r249P b)*inv (r249P b))*(inv (r249P b)*inv (r249P b)*𝟘+𝟙)+𝟙)*r248CEnergy b d = _
  rw [mul_zero,zero_add,mul_one]

private theorem unsquare {x y : QStar} (hx : 𝟘 < x) (hy : 𝟘 < y)
    (he : x*x = y*y) : x = y := by
  have hp : 𝟘 < x+y :=
    TOField.lt_of_lt_of_le hx (TOField.le_add_of_nonneg_right (TOField.le_of_lt hy))
  apply TField.mul_left_cancel' (ne_of_lt hp).symm
  rw [right_distrib, right_distrib, he, mul_comm y x, add_comm]

private theorem uninvert {x y : QStar} (hx : x ≠ 𝟘) (hy : y ≠ 𝟘)
    (he : inv x = inv y) : x = y := by
  exact (inv_inv' hx).symm.trans ((congrArg (fun t : QStar => inv t) he).trans (inv_inv' hy))

theorem recover_narrow {b d c e : TreeN} (h : TreeN.PathLT b d)
    (h₁ : r249Lambda b d TreeN.one = r249Lambda c e TreeN.one)
    (h₂ : r249Lambda b d (TreeN.succ TreeN.one) = r249Lambda c e (TreeN.succ TreeN.one)) :
    b = c := by
  rw [second_angle, second_angle, ← h₁, first_angle, mul_comm, mul_comm _ (r248CEnergy b d)] at h₂
  have he := add_right_cancel (TField.mul_left_cancel' (ne_of_lt (r249C_energy_pos b d h)).symm h₂)
  have he' := unsquare (r249C_iP_pos b) (r249C_iP_pos c) he
  have hw := uninvert (omegaNoteArity_ne_zero (TreeN.succ b)) (omegaNoteArity_ne_zero (TreeN.succ c)) he'
  exact TreeN.succ_injective (TreeN.succ_injective (TOField.natCast_injective hw))

private theorem wide_factor (b d : TreeN) :
    (r249P d + -r249P b)*inv (r249M d) = 𝟙 + -(r249M b * inv (r249M d)) := by
  have hm : r249M d ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) d
  change ((𝟙+r249M d)+ -(𝟙+r249M b))*inv (r249M d) = _
  rw [neg_add,add_add_add_comm,add_neg_cancel,zero_add,right_distrib,mul_inv_cancel' hm,neg_mul]

theorem recover_wide {b d e : TreeN}
    (h₁ : r249Lambda b d TreeN.one = r249Lambda b e TreeN.one) : d = e := by
  rw [first_angle,first_angle,r249C_energy_regroup,r249C_energy_regroup] at h₁
  have hm : 𝟘 < r249M b := natCast_pos (TreeN.zero_lt_succ _)
  have hi := r249C_iP_pos b
  have h := TField.mul_left_cancel' (ne_of_lt (TOField.mul_pos hm hi)).symm
    (TField.mul_left_cancel' (ne_of_lt hi).symm h₁)
  rw [wide_factor b d, wide_factor b e] at h
  have hn := congrArg (fun t : QStar => -t) (add_left_cancel h)
  change -(-(r249M b * inv (r249M d))) = -(-(r249M b * inv (r249M e))) at hn
  rw [neg_neg,neg_neg] at hn
  have hj := TField.mul_left_cancel' (ne_of_lt hm).symm hn
  have hw := uninvert (TField.natCast_succ_ne_zero d) (TField.natCast_succ_ne_zero e) hj
  exact TreeN.succ_injective (TOField.natCast_injective hw)

theorem two_angles_determine_widths {b d c e : TreeN} (h : TreeN.PathLT b d)
    (h₁ : r249Lambda b d TreeN.one = r249Lambda c e TreeN.one)
    (h₂ : r249Lambda b d (TreeN.succ TreeN.one) = r249Lambda c e (TreeN.succ TreeN.one)) :
    b = c ∧ d = e := by
  have he := recover_narrow h h₁ h₂
  subst c
  exact ⟨rfl,recover_wide h₁⟩

#print axioms first_angle
#print axioms second_angle
#print axioms recover_narrow
#print axioms recover_wide
#print axioms two_angles_determine_widths

end LocalStar.Rootless.PaperA
