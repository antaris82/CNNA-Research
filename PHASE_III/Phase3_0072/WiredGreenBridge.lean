import Phase3_0071.RadialGreen
import LocalStar.WiredLimit

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open LocalStar.Wired

variable {b : TreeN}

theorem p3bv_branch_inf_product (hb : TreeN.PathLT TreeN.one b) :
    (𝟙 + Rinf b)*(𝟙 + -binv b) = 𝟙 := by
  have hb0 := zero_lt_of_one_lt hb
  have h : natCast b * (𝟙 + -binv b) = bm1 b := by
    change natCast b * (𝟙 + -binv b) = natCast b + -𝟙
    rw [left_distrib,mul_one,mul_neg,natCast_mul_binv hb0]
  apply TField.mul_left_cancel' (natCast_ne_zero_of_pos' hb0)
  calc
    natCast b * ((𝟙 + Rinf b)*(𝟙 + -binv b)) = (𝟙 + Rinf b)*bm1 b := by
      rw [mul_left_comm,h]
    _ = natCast b * 𝟙 := by
      rw [right_distrib,one_mul,mul_comm (Rinf b),bm1_mul_Rinf hb,bm1,
        add_assoc,neg_add_cancel,add_zero,mul_one]

theorem p3bv_branch_inf_conductance (hb : TreeN.PathLT TreeN.one b) :
    inv (𝟙 + Rinf b) = 𝟙 + -binv b := by
  have hn := ne_zero_of_pos (one_add_pos (le_of_lt (Rinf_pos hb)))
  apply TField.mul_left_cancel' hn
  rw [mul_inv_cancel' hn,p3bv_branch_inf_product hb]

theorem p3bv_branch_finite_conductance (hb : TreeN.PathLT TreeN.zero b) (n : TreeN) :
    binv b * wiredG b n = inv (𝟙 + wiredR b n) := by
  have hn := ne_zero_of_pos (one_add_pos (wiredR_nonneg hb n))
  unfold wiredG
  rw [wiredR_succ hb n,inv_mul_distrib hn (binv_ne_zero hb),mul_left_comm,
    mul_inv_cancel' (binv_ne_zero hb),mul_one]

theorem p3bv_branch_limit_scaled (hb : TreeN.PathLT TreeN.zero b) :
    binv b * Ginf b = 𝟙 + -binv b := by
  unfold Ginf bm1
  rw [left_distrib,mul_neg,binv_mul_natCast hb,mul_one]

theorem p3bv_branch_tail_difference (hb : TreeN.PathLT TreeN.one b) (n : TreeN) :
    inv (𝟙 + wiredR b n) + -inv (𝟙 + Rinf b) = binv b * (wiredG b n + -Ginf b) := by
  rw [← p3bv_branch_finite_conductance (zero_lt_of_one_lt hb),p3bv_branch_inf_conductance hb,
    ← p3bv_branch_limit_scaled (zero_lt_of_one_lt hb),left_distrib,mul_neg]

theorem p3bv_branch_tail (hb : TreeN.PathLT TreeN.one b) (n : TreeN) :
    abs (inv (𝟙 + wiredR b n) + -inv (𝟙 + Rinf b)) ≤ eps n := by
  rw [p3bv_branch_tail_difference hb n]
  have h := wiredG_tail_bounds hb n
  have hβ := binv_nonneg (zero_lt_of_one_lt hb)
  apply le_trans (abs_le_of_bounds (mul_nonneg hβ h.1) (mul_le_mul_of_nonneg_left hβ h.2))
  have hh := mul_le_mul_of_nonneg_right (pw_nonneg hβ n) (binv_le_one (zero_lt_of_one_lt hb))
  rw [one_mul] at hh
  exact le_trans hh (pw_binv_le_eps hb n)

theorem p3bv_branch_converges (hb : TreeN.PathLT TreeN.one b) :
    TreeR.ConvergesTo (K := QStar) (fun n => TreeR.ofQ (inv (𝟙 + wiredR b n)))
      (TreeR.ofQ (inv (𝟙 + Rinf b))) :=
  tail_converges (p3bv_branch_tail hb)

theorem p3bv_radial_factor_network (hb : TreeN.PathLT TreeN.one b) :
    p3buRadialFactor (natCast b) = inv ((natCast b + 𝟙)*inv (𝟙 + Rinf b)) := by
  change inv ((natCast b+𝟙)*(𝟙 + -binv b)) = _
  rw [p3bv_branch_inf_conductance hb]

theorem p3bv_radial_factor_scaled (hb : TreeN.PathLT TreeN.one b) :
    (natCast b + 𝟙)*p3buRadialFactor (natCast b) = 𝟙 + Rinf b := by
  have hn := ne_zero_of_pos (one_add_pos (le_of_lt (Rinf_pos hb)))
  have hp : (natCast (K := QStar) b + 𝟙) ≠ 𝟘 := by
    rw [add_comm]
    exact ne_zero_of_pos (one_add_pos (natCast_nonneg b))
  rw [p3bv_radial_factor_network hb,inv_mul_distrib hp (inv_ne_zero hn),← mul_assoc,
    mul_inv_cancel' hp,one_mul,TOField.inv_inv' hn]

theorem p3bv_branch_resistance_scaled (hb : TreeN.PathLT TreeN.one b) :
    natCast b * Rinf b = 𝟙 + Rinf b := by
  calc
    natCast b * Rinf b = (bm1 b + 𝟙)*Rinf b := by
      unfold bm1
      rw [add_assoc,neg_add_cancel,add_zero]
    _ = 𝟙 + Rinf b := by rw [right_distrib,bm1_mul_Rinf hb,one_mul]

theorem p3bv_radial_resistance_measured (hb : TreeN.PathLT TreeN.one b) (d : TreeN) :
    (natCast b + 𝟙)*p3buRadialResistance (natCast b) d = (𝟙+𝟙)*(natCast b * wiredR b d) := by
  let a : QStar := natCast b
  let f := p3buRadialFactor a
  let p := pw (binv b) d
  change (a+𝟙)*p3buRadialResistance a d = _
  unfold p3buRadialResistance
  rw [p3bu_radial_zero]
  change (a+𝟙)*((𝟙+𝟙)*(f + -(f*p))) = _
  have he : f + -(f*p) = f*(𝟙 + -p) := by rw [mul_sub,mul_one]
  rw [he,mul_left_comm (a+𝟙) (𝟙+𝟙),← mul_assoc (a+𝟙) f,
    show (a+𝟙)*f = 𝟙 + Rinf b from p3bv_radial_factor_scaled hb,
    ← p3bv_branch_resistance_scaled hb,mul_assoc,
    mul_comm (Rinf b) (𝟙 + -p)]
  rw [wiredR_closed hb]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bv_branch_inf_product
#print axioms LocalStar.Rootless.p3bv_branch_inf_conductance
#print axioms LocalStar.Rootless.p3bv_branch_finite_conductance
#print axioms LocalStar.Rootless.p3bv_branch_limit_scaled
#print axioms LocalStar.Rootless.p3bv_branch_tail_difference
#print axioms LocalStar.Rootless.p3bv_branch_tail
#print axioms LocalStar.Rootless.p3bv_branch_converges
#print axioms LocalStar.Rootless.p3bv_radial_factor_network
#print axioms LocalStar.Rootless.p3bv_radial_factor_scaled
#print axioms LocalStar.Rootless.p3bv_branch_resistance_scaled
#print axioms LocalStar.Rootless.p3bv_radial_resistance_measured
