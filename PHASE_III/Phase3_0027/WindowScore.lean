import Phase3_0026.QuaternionPath
import Phase3_0019.TransferTail
import Phase3_0014.DirectedCoupling
import Phase3_0015.PairQuadraticScore
import LocalStar.ZornCoord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))
local notation "n3" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
local notation "n4" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
local notation "T" => p3zConjugatedJ o b x ρ n1 n2
local notation "w" => p3oRawWeight b (x::ρ)
local notation "q" => (fun i => TreeR.ofQ (p3fIncrementQ b (x::ρ) i))
local notation "W" => p3sScore o b x ρ

private theorem p3aa_cell_00 (a d : TreeR QStar) : c (T a d (u n0)) n0 = 𝟘 := by
  rw [p3z_quaternion_coeff_zero,p3j_unit_offdiag o b x ρ n1 n0 (by decide),p3j_unit_offdiag o b x ρ n2 n0 (by decide)]
  simp only [mul_zero,add_zero,neg_zero]

private theorem p3aa_cell_01 (a d : TreeR QStar) : c (T a d (u n0)) n1 = a := by
  rw [p3z_quaternion_coeff_one,p3k_unit_coefficient_self,p3j_unit_offdiag o b x ρ n3 n0 (by decide)]
  simp only [mul_one,mul_zero,add_zero]

private theorem p3aa_cell_02 (a d : TreeR QStar) : c (T a d (u n0)) n2 = d := by
  rw [p3z_quaternion_coeff_two,p3j_unit_offdiag o b x ρ n3 n0 (by decide),p3k_unit_coefficient_self]
  simp only [mul_zero,mul_one,neg_zero,zero_add]

private theorem p3aa_cell_03 (a d : TreeR QStar) : c (T a d (u n0)) n3 = 𝟘 := by
  rw [p3z_quaternion_coeff_three,p3j_unit_offdiag o b x ρ n2 n0 (by decide),p3j_unit_offdiag o b x ρ n1 n0 (by decide)]
  simp only [mul_zero,neg_zero,add_zero]

private theorem p3aa_cell_10 (a d : TreeR QStar) : c (T a d (u n1)) n0 = -a := by
  rw [p3z_quaternion_coeff_zero,p3k_unit_coefficient_self,p3j_unit_offdiag o b x ρ n2 n1 (by decide)]
  simp only [mul_one,mul_zero,add_zero]

private theorem p3aa_cell_11 (a d : TreeR QStar) : c (T a d (u n1)) n1 = 𝟘 := by
  rw [p3z_quaternion_coeff_one,p3j_unit_offdiag o b x ρ n0 n1 (by decide),p3j_unit_offdiag o b x ρ n3 n1 (by decide)]
  simp only [mul_zero,add_zero]

private theorem p3aa_cell_12 (a d : TreeR QStar) : c (T a d (u n1)) n2 = 𝟘 := by
  rw [p3z_quaternion_coeff_two,p3j_unit_offdiag o b x ρ n3 n1 (by decide),p3j_unit_offdiag o b x ρ n0 n1 (by decide)]
  simp only [mul_zero,neg_zero,add_zero]

private theorem p3aa_cell_13 (a d : TreeR QStar) : c (T a d (u n1)) n3 = -d := by
  rw [p3z_quaternion_coeff_three,p3j_unit_offdiag o b x ρ n2 n1 (by decide),p3k_unit_coefficient_self]
  simp only [mul_zero,mul_one,zero_add]

private theorem p3aa_cell_20 (a d : TreeR QStar) : c (T a d (u n2)) n0 = -d := by
  rw [p3z_quaternion_coeff_zero,p3j_unit_offdiag o b x ρ n1 n2 (by decide),p3k_unit_coefficient_self]
  simp only [mul_zero,mul_one,zero_add]

private theorem p3aa_cell_21 (a d : TreeR QStar) : c (T a d (u n2)) n1 = 𝟘 := by
  rw [p3z_quaternion_coeff_one,p3j_unit_offdiag o b x ρ n0 n2 (by decide),p3j_unit_offdiag o b x ρ n3 n2 (by decide)]
  simp only [mul_zero,add_zero]

private theorem p3aa_cell_22 (a d : TreeR QStar) : c (T a d (u n2)) n2 = 𝟘 := by
  rw [p3z_quaternion_coeff_two,p3j_unit_offdiag o b x ρ n3 n2 (by decide),p3j_unit_offdiag o b x ρ n0 n2 (by decide)]
  simp only [mul_zero,neg_zero,add_zero]

private theorem p3aa_cell_23 (a d : TreeR QStar) : c (T a d (u n2)) n3 = a := by
  rw [p3z_quaternion_coeff_three,p3k_unit_coefficient_self,p3j_unit_offdiag o b x ρ n1 n2 (by decide)]
  simp only [mul_one,mul_zero,neg_zero,add_zero]

private theorem p3aa_cell_30 (a d : TreeR QStar) : c (T a d (u n3)) n0 = 𝟘 := by
  rw [p3z_quaternion_coeff_zero,p3j_unit_offdiag o b x ρ n1 n3 (by decide),p3j_unit_offdiag o b x ρ n2 n3 (by decide)]
  simp only [mul_zero,add_zero,neg_zero]

private theorem p3aa_cell_31 (a d : TreeR QStar) : c (T a d (u n3)) n1 = d := by
  rw [p3z_quaternion_coeff_one,p3j_unit_offdiag o b x ρ n0 n3 (by decide),p3k_unit_coefficient_self]
  simp only [mul_zero,mul_one,zero_add]

private theorem p3aa_cell_32 (a d : TreeR QStar) : c (T a d (u n3)) n2 = -a := by
  rw [p3z_quaternion_coeff_two,p3k_unit_coefficient_self,p3j_unit_offdiag o b x ρ n0 n3 (by decide)]
  simp only [mul_one,mul_zero,add_zero]

private theorem p3aa_cell_33 (a d : TreeR QStar) : c (T a d (u n3)) n3 = 𝟘 := by
  rw [p3z_quaternion_coeff_three,p3j_unit_offdiag o b x ρ n2 n3 (by decide),p3j_unit_offdiag o b x ρ n1 n3 (by decide)]
  simp only [mul_zero,neg_zero,add_zero]

private theorem p3aa_score_cert : polyCheck
    ((((PE.var i5*PE.var i5)*((PE.zero)*(PE.zero)))+(((PE.var i5*PE.var i4)*((-(PE.var i0))*(-(PE.var i0))))+(((PE.var i5*PE.var i3)*((PE.var i1)*(PE.var i1)))+(((PE.var i5*PE.var i2)*((PE.zero)*(PE.zero)))+PE.zero))))+((((PE.var i4*PE.var i5)*((PE.var i0)*(PE.var i0)))+(((PE.var i4*PE.var i4)*((PE.zero)*(PE.zero)))+(((PE.var i4*PE.var i3)*((PE.zero)*(PE.zero)))+(((PE.var i4*PE.var i2)*((-(PE.var i1))*(-(PE.var i1))))+PE.zero))))+((((PE.var i3*PE.var i5)*((-(PE.var i1))*(-(PE.var i1))))+(((PE.var i3*PE.var i4)*((PE.zero)*(PE.zero)))+(((PE.var i3*PE.var i3)*((PE.zero)*(PE.zero)))+(((PE.var i3*PE.var i2)*((-(PE.var i0))*(-(PE.var i0))))+PE.zero))))+((((PE.var i2*PE.var i5)*((PE.zero)*(PE.zero)))+(((PE.var i2*PE.var i4)*((PE.var i1)*(PE.var i1)))+(((PE.var i2*PE.var i3)*((PE.var i0)*(PE.var i0)))+(((PE.var i2*PE.var i2)*((PE.zero)*(PE.zero)))+PE.zero))))+PE.zero))))
    (((PE.var i0*PE.var i0)*(PE.var i2*PE.var i3+PE.var i4*PE.var i5)+(PE.var i1*PE.var i1)*(PE.var i2*PE.var i4+PE.var i3*PE.var i5))+((PE.var i0*PE.var i0)*(PE.var i2*PE.var i3+PE.var i4*PE.var i5)+(PE.var i1*PE.var i1)*(PE.var i2*PE.var i4+PE.var i3*PE.var i5))) = true := by decide +kernel

theorem p3aa_window_score (a d : TreeR QStar) : W (T a d) n4 = ((a*a)*(q n0*q n1+q n2*q n3)+(d*d)*(q n0*q n2+q n1*q n3))+((a*a)*(q n0*q n1+q n2*q n3)+(d*d)*(q n0*q n2+q n1*q n3)) := by
  change (((w n3 n3*(c (T a d (u n3)) n3*c (T a d (u n3)) n3))+((w n3 n2*(c (T a d (u n3)) n2*c (T a d (u n3)) n2))+((w n3 n1*(c (T a d (u n3)) n1*c (T a d (u n3)) n1))+((w n3 n0*(c (T a d (u n3)) n0*c (T a d (u n3)) n0))+𝟘))))+(((w n2 n3*(c (T a d (u n2)) n3*c (T a d (u n2)) n3))+((w n2 n2*(c (T a d (u n2)) n2*c (T a d (u n2)) n2))+((w n2 n1*(c (T a d (u n2)) n1*c (T a d (u n2)) n1))+((w n2 n0*(c (T a d (u n2)) n0*c (T a d (u n2)) n0))+𝟘))))+(((w n1 n3*(c (T a d (u n1)) n3*c (T a d (u n1)) n3))+((w n1 n2*(c (T a d (u n1)) n2*c (T a d (u n1)) n2))+((w n1 n1*(c (T a d (u n1)) n1*c (T a d (u n1)) n1))+((w n1 n0*(c (T a d (u n1)) n0*c (T a d (u n1)) n0))+𝟘))))+(((w n0 n3*(c (T a d (u n0)) n3*c (T a d (u n0)) n3))+((w n0 n2*(c (T a d (u n0)) n2*c (T a d (u n0)) n2))+((w n0 n1*(c (T a d (u n0)) n1*c (T a d (u n0)) n1))+((w n0 n0*(c (T a d (u n0)) n0*c (T a d (u n0)) n0))+𝟘))))+𝟘)))) = _
  rw [p3aa_cell_33 o b x ρ a d,p3aa_cell_32 o b x ρ a d,p3aa_cell_31 o b x ρ a d,p3aa_cell_30 o b x ρ a d,p3aa_cell_23 o b x ρ a d,p3aa_cell_22 o b x ρ a d,p3aa_cell_21 o b x ρ a d,p3aa_cell_20 o b x ρ a d,p3aa_cell_13 o b x ρ a d,p3aa_cell_12 o b x ρ a d,p3aa_cell_11 o b x ρ a d,p3aa_cell_10 o b x ρ a d,p3aa_cell_03 o b x ρ a d,p3aa_cell_02 o b x ρ a d,p3aa_cell_01 o b x ρ a d,p3aa_cell_00 o b x ρ a d]
  unfold p3oRawWeight
  simp only [TreeR.ofQ_mul]
  exact polyCheck_sound (ρ := lookup [a,d,q n0,q n1,q n2,q n3]) p3aa_score_cert

private theorem p3aa_loss_cert : polyCheck
    (((PE.var i2*PE.var i3+PE.var i4*PE.var i5)+(PE.var i2*PE.var i3+PE.var i4*PE.var i5))+ -(((PE.var i0*PE.var i0)*(PE.var i2*PE.var i3+PE.var i4*PE.var i5)+(PE.var i1*PE.var i1)*(PE.var i2*PE.var i4+PE.var i3*PE.var i5))+((PE.var i0*PE.var i0)*(PE.var i2*PE.var i3+PE.var i4*PE.var i5)+(PE.var i1*PE.var i1)*(PE.var i2*PE.var i4+PE.var i3*PE.var i5))))
    ((((PE.var i1*PE.var i1)*((PE.var i2 + -PE.var i5)*(PE.var i3 + -PE.var i4)))+((PE.var i1*PE.var i1)*((PE.var i2 + -PE.var i5)*(PE.var i3 + -PE.var i4))))+((PE.one + -(PE.var i0*PE.var i0+PE.var i1*PE.var i1))*((PE.var i2*PE.var i3+PE.var i4*PE.var i5)+(PE.var i2*PE.var i3+PE.var i4*PE.var i5)))) = true := by decide +kernel

private theorem p3aa_loss_alg (a d r s t v : TreeR QStar) (h : a*a+d*d = 𝟙) :
    (r*s+t*v+(r*s+t*v))+ -(((a*a)*(r*s+t*v)+(d*d)*(r*t+s*v))+((a*a)*(r*s+t*v)+(d*d)*(r*t+s*v))) =
      (d*d)*((r+ -v)*(s+ -t))+(d*d)*((r+ -v)*(s+ -t)) := by
  calc
    _ = ((d*d)*((r+ -v)*(s+ -t))+(d*d)*((r+ -v)*(s+ -t)))+
      (𝟙 + -(a*a+d*d))*((r*s+t*v)+(r*s+t*v)) := polyCheck_sound (ρ := lookup [a,d,r,s,t,v]) p3aa_loss_cert
    _ = _ := by rw [h,add_neg_cancel,zero_mul,add_zero]

theorem p3aa_window_J_score : W J n4 = (q n0*q n1+q n2*q n3)+(q n0*q n1+q n2*q n3) := by
  have h : T 𝟙 𝟘 = J := funext (p3z_conjugated_one o b x ρ n1 n2 (by decide))
  have he := p3aa_window_score o b x ρ 𝟙 𝟘
  rw [h] at he
  simp only [one_mul,zero_mul,add_zero] at he
  exact he

theorem p3aa_window_score_loss (a d : TreeR QStar) (h : a*a+d*d = 𝟙) :
    W J n4 + -(W (T a d) n4) = (d*d)*((q n0+ -(q n3))*(q n1+ -(q n2)))+
      (d*d)*((q n0+ -(q n3))*(q n1+ -(q n2))) := by
  rw [p3aa_window_J_score,p3aa_window_score]
  exact p3aa_loss_alg a d (q n0) (q n1) (q n2) (q n3) h

theorem p3aa_window_score_strict (a d : TreeR QStar) (hc : a*a+d*d = 𝟙) (hd : TreeR.RApart d 𝟘) :
    W (T a d) n4 < W J n4 := by
  have hsq : 𝟘 < d*d := by
    rcases hd with hd | hd
    · have h := TreeR.add_lt_add_right (-d) hd
      rw [add_neg_cancel,zero_add] at h
      have hp := TreeR.mul_pos h h
      rw [neg_mul_neg] at hp
      exact hp
    · exact TreeR.mul_pos hd hd
  have h03 := TreeR.add_lt_add_right (-(q n3)) (p3n_increment_decreases b x ρ n0 n3 (by decide))
  have h12 := TreeR.add_lt_add_right (-(q n2)) (p3n_increment_decreases b x ρ n1 n2 (by decide))
  rw [add_neg_cancel] at h03 h12
  have hp := TreeR.mul_pos hsq (TreeR.mul_pos h03 h12)
  have hh := TreeR.add_lt_add_right ((d*d)*((q n0+ -(q n3))*(q n1+ -(q n2)))) hp
  rw [zero_add] at hh
  have hpos := TreeR.lt_trans hp hh
  rw [← p3aa_window_score_loss o b x ρ a d hc] at hpos
  have h := TreeR.add_lt_add_right (W (T a d) n4) hpos
  rw [zero_add,sub_add_cancel'] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3aa_window_score
#print axioms LocalStar.Rootless.p3aa_window_J_score
#print axioms LocalStar.Rootless.p3aa_window_score_loss
#print axioms LocalStar.Rootless.p3aa_window_score_strict
