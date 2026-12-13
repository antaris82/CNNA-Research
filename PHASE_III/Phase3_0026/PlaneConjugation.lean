import Phase3_0011.MatrixUnits
import Phase3_0013.OrderedPair
import Phase3_0022.SignActions
import LocalStar.ZornCoord
import Phase3_0009.PairMasks
import Phase3_0009.PairDynamics
import Phase3_0010.DiagonalObstruction
import Phase3_0008.PairSpaceLaws

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

private theorem p3z_plane_linear_cert : polyCheck
    ((PE.var i2+(PE.var i0 + -PE.one)*PE.var i2)+PE.var i1*PE.var i3)
    (PE.var i0*PE.var i2+PE.var i1*PE.var i3) = true := by decide +kernel

private theorem p3z_plane_linear_alg (a d x y : TreeR QStar) :
    (x+(a+ -𝟙)*x)+d*y = a*x+d*y :=
  polyCheck_sound (ρ := lookup [a,d,x,y]) p3z_plane_linear_cert

private theorem p3z_plane_inverse_left_cert : polyCheck
    (PE.var i0*(PE.var i0*PE.var i2+ -(PE.var i1*PE.var i3)) +
      -((-PE.var i1)*(PE.var i0*PE.var i3+PE.var i1*PE.var i2)))
    ((PE.var i0*PE.var i0+PE.var i1*PE.var i1)*PE.var i2) = true := by decide +kernel

private theorem p3z_plane_inverse_left_alg (a d x y : TreeR QStar) :
    a*(a*x+ -(d*y))+ -((-d)*(a*y+d*x)) = (a*a+d*d)*x :=
  polyCheck_sound (ρ := lookup [a,d,x,y]) p3z_plane_inverse_left_cert

private theorem p3z_plane_inverse_right_cert : polyCheck
    (PE.var i0*(PE.var i0*PE.var i3+PE.var i1*PE.var i2)+
      (-PE.var i1)*(PE.var i0*PE.var i2+ -(PE.var i1*PE.var i3)))
    ((PE.var i0*PE.var i0+PE.var i1*PE.var i1)*PE.var i3) = true := by decide +kernel

private theorem p3z_plane_inverse_right_alg (a d x y : TreeR QStar) :
    a*(a*y+d*x)+(-d)*(a*x+ -(d*y)) = (a*a+d*d)*y :=
  polyCheck_sound (ρ := lookup [a,d,x,y]) p3z_plane_inverse_right_cert

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ
local notation "A₋" => p3hPairNeg o b x ρ
local notation "Aₛ" => p3hPairScale o b x ρ
local notation "M" => p3kPairMatrixUnit o b x ρ
local notation "K" => p3kPairSkew o b x ρ

def p3zPlaneProjection (i j : TreeN) (A : V) : V := A₊ (M i i A) (M j j A)

local notation "P" => p3zPlaneProjection o b x ρ

def p3zPlaneRotation (i j : TreeN) (a d : TreeR QStar) (A : V) : V :=
  A₊ (A₊ A (Aₛ (a+ -𝟙) (P i j A))) (Aₛ d (K j i A))

local notation "G" => p3zPlaneRotation o b x ρ

theorem p3z_plane_projection_left (i j : TreeN) (h : i ≠ j) (A : V) : c (P i j A) i = c A i := by
  unfold p3zPlaneProjection
  rw [p3i_coeff_add,p3k_matrix_unit_coefficient,p3k_matrix_unit_coefficient,p3k_unit_coefficient_self,
    p3j_unit_offdiag o b x ρ i j h,mul_one,mul_zero,add_zero]

theorem p3z_plane_projection_right (i j : TreeN) (h : i ≠ j) (A : V) : c (P i j A) j = c A j := by
  unfold p3zPlaneProjection
  rw [p3i_coeff_add,p3k_matrix_unit_coefficient,p3k_matrix_unit_coefficient,p3j_unit_offdiag o b x ρ j i h.symm,
    p3k_unit_coefficient_self,mul_zero,mul_one,zero_add]

theorem p3z_plane_projection_outside (i j k : TreeN) (hi : k ≠ i) (hj : k ≠ j) (A : V) : c (P i j A) k = 𝟘 := by
  unfold p3zPlaneProjection
  rw [p3i_coeff_add,p3k_matrix_unit_coefficient,p3k_matrix_unit_coefficient,
    p3j_unit_offdiag o b x ρ k i hi,p3j_unit_offdiag o b x ρ k j hj,mul_zero,mul_zero,add_zero]

theorem p3z_plane_skew_left (i j : TreeN) (h : i ≠ j) (A : V) : c (K j i A) i = -c A j := by
  unfold p3kPairSkew
  rw [p3i_coeff_add,p3i_coeff_neg,p3k_matrix_unit_coefficient,p3k_matrix_unit_coefficient,
    p3j_unit_offdiag o b x ρ i j h,p3k_unit_coefficient_self,mul_zero,mul_one,zero_add]

theorem p3z_plane_skew_right (i j : TreeN) (h : i ≠ j) (A : V) : c (K j i A) j = c A i := by
  unfold p3kPairSkew
  rw [p3i_coeff_add,p3i_coeff_neg,p3k_matrix_unit_coefficient,p3k_matrix_unit_coefficient,
    p3k_unit_coefficient_self,p3j_unit_offdiag o b x ρ j i h.symm,mul_one,mul_zero,neg_zero,add_zero]

theorem p3z_plane_skew_outside (i j k : TreeN) (hi : k ≠ i) (hj : k ≠ j) (A : V) : c (K j i A) k = 𝟘 := by
  unfold p3kPairSkew
  rw [p3i_coeff_add,p3i_coeff_neg,p3k_matrix_unit_coefficient,p3k_matrix_unit_coefficient,
    p3j_unit_offdiag o b x ρ k j hj,p3j_unit_offdiag o b x ρ k i hi,mul_zero,mul_zero,neg_zero,add_zero]

theorem p3z_plane_rotation_left (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (A : V) :
    c (G i j a d A) i = a*c A i + -(d*c A j) := by
  unfold p3zPlaneRotation
  rw [p3i_coeff_add,p3i_coeff_add,p3i_coeff_scale,p3i_coeff_scale,
    p3z_plane_projection_left o b x ρ i j h,p3z_plane_skew_left o b x ρ i j h,p3z_plane_linear_alg,mul_neg]

theorem p3z_plane_rotation_right (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (A : V) :
    c (G i j a d A) j = a*c A j + d*c A i := by
  unfold p3zPlaneRotation
  rw [p3i_coeff_add,p3i_coeff_add,p3i_coeff_scale,p3i_coeff_scale,
    p3z_plane_projection_right o b x ρ i j h,p3z_plane_skew_right o b x ρ i j h,p3z_plane_linear_alg]

theorem p3z_plane_rotation_outside (i j k : TreeN) (hi : k ≠ i) (hj : k ≠ j) (a d : TreeR QStar) (A : V) :
    c (G i j a d A) k = c A k := by
  unfold p3zPlaneRotation
  rw [p3i_coeff_add,p3i_coeff_add,p3i_coeff_scale,p3i_coeff_scale,
    p3z_plane_projection_outside o b x ρ i j k hi hj,p3z_plane_skew_outside o b x ρ i j k hi hj,mul_zero,mul_zero,add_zero,add_zero]

theorem p3z_plane_inverse (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (A : V) :
    G i j a (-d) (G i j a d A) = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro k
  change c (G i j a (-d) (G i j a d A)) k = c A k
  by_cases hi : k = i
  · subst k
    rw [p3z_plane_rotation_left o b x ρ i j h,p3z_plane_rotation_left o b x ρ i j h,
      p3z_plane_rotation_right o b x ρ i j h,p3z_plane_inverse_left_alg,hd,one_mul]
  · by_cases hj : k = j
    · subst k
      rw [p3z_plane_rotation_right o b x ρ i j h,p3z_plane_rotation_right o b x ρ i j h,
        p3z_plane_rotation_left o b x ρ i j h,p3z_plane_inverse_right_alg,hd,one_mul]
    · rw [p3z_plane_rotation_outside o b x ρ i j k hi hj,p3z_plane_rotation_outside o b x ρ i j k hi hj]

theorem p3z_plane_inverse_rev (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (A : V) :
    G i j a d (G i j a (-d) A) = A := by
  have he := p3z_plane_inverse o b x ρ i j h a (-d) (by rw [neg_mul_neg,hd]) A
  rw [neg_neg] at he
  exact he

theorem p3z_pair_add_left (A B C : V) : E (A₊ A B) C = E A C+E B C := by
  unfold p3hPairE
  rw [p3h_pair_realize_add,omegaHaarCompletion_pair_add_left]

theorem p3z_pair_neg_right (A B : V) : E A (A₋ B) = -E A B := by
  unfold p3hPairE
  rw [p3h_pair_realize_neg,omegaHaarCompletion_pair_neg_right]

theorem p3z_plane_projection_adjoint (i j : TreeN) (A B : V) : E (P i j A) B = E A (P i j B) := by
  unfold p3zPlaneProjection
  rw [p3z_pair_add_left,p3h_pair_E_add_right,p3k_matrix_unit_adjoint,p3k_matrix_unit_adjoint]

theorem p3z_plane_rotation_adjoint (i j : TreeN) (a d : TreeR QStar) (A B : V) :
    E (G i j a d A) B = E A (G i j a (-d) B) := by
  unfold p3zPlaneRotation
  rw [p3z_pair_add_left,p3z_pair_add_left,p3m_pair_scale_left,p3m_pair_scale_left,
    p3z_plane_projection_adjoint,p3k_pair_skew_adjoint,p3h_pair_E_add_right,p3h_pair_E_add_right,
    p3h_pair_E_scale_right,p3h_pair_E_scale_right,mul_neg,neg_mul]

theorem p3z_plane_rotation_neg (i j : TreeN) (a d : TreeR QStar) (A : V) : G i j a d (A₋ A) = A₋ (G i j a d A) := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro k
  change c (G i j a d (A₋ A)) k = c (A₋ (G i j a d A)) k
  rw [p3i_coeff_neg,p3m_coeff_pair,p3m_coeff_pair]
  have he (B : V) : E (u k) (G i j a d B) = E (G i j a (-d) (u k)) B := by
    rw [p3z_plane_rotation_adjoint,neg_neg]
  rw [he,he,p3z_pair_neg_right]

theorem p3z_plane_rotation_pair (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (A B : V) :
    E (G i j a d A) (G i j a d B) = E A B := by
  rw [p3z_plane_rotation_adjoint,p3z_plane_inverse o b x ρ i j h a d hd]

theorem p3z_plane_rotation_fixed (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (A : V)
    (hi : c A i = 𝟘) (hj : c A j = 𝟘) : G i j a d A = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro k
  change c (G i j a d A) k = c A k
  by_cases hk : k = i
  · subst k
    rw [p3z_plane_rotation_left o b x ρ i j h,hi,hj,mul_zero,mul_zero,neg_zero,add_zero]
  · by_cases hl : k = j
    · subst k
      rw [p3z_plane_rotation_right o b x ρ i j h,hi,hj,mul_zero,mul_zero,add_zero]
    · exact p3z_plane_rotation_outside o b x ρ i j k hk hl a d A

theorem p3z_plane_rotation_one (i j : TreeN) (h : i ≠ j) (A : V) : G i j 𝟙 𝟘 A = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro k
  change c (G i j 𝟙 𝟘 A) k = c A k
  by_cases hi : k = i
  · subst k
    rw [p3z_plane_rotation_left o b x ρ i j h,one_mul,zero_mul,neg_zero,add_zero]
  · by_cases hj : k = j
    · subst k
      rw [p3z_plane_rotation_right o b x ρ i j h,one_mul,zero_mul,add_zero]
    · exact p3z_plane_rotation_outside o b x ρ i j k hi hj 𝟙 𝟘 A

def p3zConjugatedJ (i j : TreeN) (a d : TreeR QStar) (A : V) : V := G i j a d (J (G i j a (-d) A))

local notation "T" => p3zConjugatedJ o b x ρ

theorem p3z_conjugated_skew (i j : TreeN) (a d : TreeR QStar) (A B : V) : E (T i j a d A) B = -E A (T i j a d B) := by
  unfold p3zConjugatedJ
  rw [p3z_plane_rotation_adjoint,p3h_pair_J_skew,p3z_plane_rotation_adjoint,neg_neg]

theorem p3z_conjugated_square (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (A : V) :
    T i j a d (T i j a d A) = A₋ A := by
  unfold p3zConjugatedJ
  rw [p3z_plane_inverse o b x ρ i j h a d hd,p3h_pair_J_square,p3z_plane_rotation_neg,p3z_plane_inverse_rev o b x ρ i j h a d hd]

theorem p3z_conjugated_pair (i j : TreeN) (h : i ≠ j) (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (A B : V) :
    E (T i j a d A) (T i j a d B) = E A B := by
  unfold p3zConjugatedJ
  rw [p3z_plane_rotation_pair o b x ρ i j h a d hd,p3h_pair_J_isometry,
    p3z_plane_rotation_pair o b x ρ i j h a (-d) (by rw [neg_mul_neg,hd])]

theorem p3z_conjugated_one (i j : TreeN) (h : i ≠ j) (A : V) : T i j 𝟙 𝟘 A = J A := by
  unfold p3zConjugatedJ
  rw [neg_zero,p3z_plane_rotation_one o b x ρ i j h,p3z_plane_rotation_one o b x ρ i j h]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3zPlaneProjection
#print axioms LocalStar.Rootless.p3zPlaneRotation
#print axioms LocalStar.Rootless.p3z_plane_projection_left
#print axioms LocalStar.Rootless.p3z_plane_projection_right
#print axioms LocalStar.Rootless.p3z_plane_projection_outside
#print axioms LocalStar.Rootless.p3z_plane_skew_left
#print axioms LocalStar.Rootless.p3z_plane_skew_right
#print axioms LocalStar.Rootless.p3z_plane_skew_outside
#print axioms LocalStar.Rootless.p3z_plane_rotation_left
#print axioms LocalStar.Rootless.p3z_plane_rotation_right
#print axioms LocalStar.Rootless.p3z_plane_rotation_outside
#print axioms LocalStar.Rootless.p3z_plane_inverse
#print axioms LocalStar.Rootless.p3z_plane_inverse_rev
#print axioms LocalStar.Rootless.p3z_pair_add_left
#print axioms LocalStar.Rootless.p3z_pair_neg_right
#print axioms LocalStar.Rootless.p3z_plane_projection_adjoint
#print axioms LocalStar.Rootless.p3z_plane_rotation_adjoint
#print axioms LocalStar.Rootless.p3z_plane_rotation_neg
#print axioms LocalStar.Rootless.p3z_plane_rotation_pair
#print axioms LocalStar.Rootless.p3z_plane_rotation_fixed
#print axioms LocalStar.Rootless.p3z_plane_rotation_one
#print axioms LocalStar.Rootless.p3zConjugatedJ
#print axioms LocalStar.Rootless.p3z_conjugated_skew
#print axioms LocalStar.Rootless.p3z_conjugated_square
#print axioms LocalStar.Rootless.p3z_conjugated_pair
#print axioms LocalStar.Rootless.p3z_conjugated_one
