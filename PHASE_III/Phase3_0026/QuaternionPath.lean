import Phase3_0026.PlaneConjugation
import Phase3_0020.CofinalOptimality
import Phase3_0011.GlobalMatrixUnits
import Phase3_0011.ResponseExpressions
import Phase3_0022.SignedResponse
import Phase3_0010.DiagonalObstruction
import Phase3_0009.ProjectionLimits
import Phase3_0016.TransferBounds

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3zPlaneMask (i j k : TreeN) : Bool := if k = i then false else if k = j then false else true

def p3zInducedBits (s : TreeN → Bool) (n : TreeN) : Bool := s (p3gTwice n) == s (TreeN.succ (p3gTwice n))

theorem p3z_sign_product (s t : Bool) : p3iSign s*p3iSign t = p3iSign (s == t) := by
  cases s <;> cases t
  · change (-𝟙 : TreeR QStar)*(-𝟙) = 𝟙
    rw [neg_mul_neg,mul_one]
  · change (-𝟙 : TreeR QStar)*𝟙 = -𝟙
    rw [mul_one]
  · change (𝟙 : TreeR QStar)*(-𝟙) = -𝟙
    rw [one_mul]
  · change (𝟙 : TreeR QStar)*𝟙 = 𝟙
    rw [mul_one]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "J" => p3hPairJ o b x ρ
local notation "D" => p3vDiagonal o b x ρ
local notation "G" => p3zPlaneRotation o b x ρ
local notation "T" => p3zConjugatedJ o b x ρ
local notation "M" => p3kGlobalMatrixExpr o b x ρ
local notation "ev" => p3gTwice
local notation "n0" => TreeN.zero
local notation "n1" => (TreeN.succ TreeN.zero)
local notation "n2" => (TreeN.succ (TreeN.succ TreeN.zero))

theorem p3z_diagonal_conjugated_bits (s : TreeN → Bool) (A : V) : D s (J (D s A)) = p3vSignedJ o b x ρ (p3zInducedBits s) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (D s (J (D s A))) i = c (p3vSignedJ o b x ρ (p3zInducedBits s) A) i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · rw [p3v_diagonal_coeff,p3i_pair_J_even,p3v_diagonal_coeff,p3v_signed_coeff_even,mul_neg,← mul_assoc,p3z_sign_product] <;> rfl
  · rw [p3v_diagonal_coeff,p3i_pair_J_odd,p3v_diagonal_coeff,p3v_signed_coeff_odd,← mul_assoc,
      mul_comm (p3iSign (s (TreeN.succ (ev n)))) (p3iSign (s (ev n))),p3z_sign_product] <;> rfl

theorem p3z_plane_rotation_minus_one (i j : TreeN) (h : i ≠ j) (A : V) : G i j (-𝟙) 𝟘 A = D (p3zPlaneMask i j) A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro k
  change c (G i j (-𝟙) 𝟘 A) k = c (D (p3zPlaneMask i j) A) k
  rw [p3v_diagonal_coeff]
  by_cases hi : k = i
  · subst k
    rw [p3z_plane_rotation_left o b x ρ i j h]
    unfold p3zPlaneMask
    rw [ite_eq_left rfl]
    change (-𝟙 : TreeR QStar)*c A i + -(𝟘*c A j) = (-𝟙)*c A i
    rw [zero_mul,neg_zero,add_zero]
  · by_cases hj : k = j
    · subst k
      rw [p3z_plane_rotation_right o b x ρ i j h]
      unfold p3zPlaneMask
      rw [ite_eq_right h.symm,ite_eq_left rfl]
      change (-𝟙 : TreeR QStar)*c A j + 𝟘*c A i = (-𝟙)*c A j
      rw [zero_mul,add_zero]
    · rw [p3z_plane_rotation_outside o b x ρ i j k hi hj]
      unfold p3zPlaneMask
      rw [ite_eq_right hi,ite_eq_right hj]
      change c A k = 𝟙*c A k
      rw [one_mul]

theorem p3z_conjugated_minus_one (i j : TreeN) (h : i ≠ j) (A : V) :
    T i j (-𝟙) 𝟘 A = p3vSignedJ o b x ρ (p3zInducedBits (p3zPlaneMask i j)) A := by
  unfold p3zConjugatedJ
  rw [neg_zero,p3z_plane_rotation_minus_one o b x ρ i j h,p3z_plane_rotation_minus_one o b x ρ i j h,p3z_diagonal_conjugated_bits]

def p3zPlaneExpr (i j : TreeN) (a d : TreeR QStar) : R181ResponseExpr :=
  .sum (.sum .unit (.scale (a+ -𝟙) (.sum (M i i) (M j j)))) (.scale d (p3kSkewExpr o b x ρ j i))

theorem p3z_eval_plane (i j : TreeN) (a d : TreeR QStar) (A : V) :
    r181ResponseEval o (p3zPlaneExpr o b x ρ i j a d) (R A) = R (G i j a d A) := by
  change omegaHaarCompletion_add o (omegaHaarCompletion_add o (R A)
    (omegaHaarCompletion_scale o (a+ -𝟙) (omegaHaarCompletion_add o (r181ResponseEval o (M i i) (R A))
      (r181ResponseEval o (M j j) (R A))))) (omegaHaarCompletion_scale o d (r181ResponseEval o (p3kSkewExpr o b x ρ j i) (R A))) = _
  rw [p3k_global_matrix_realized,p3k_global_matrix_realized,p3k_eval_skew]
  unfold p3zPlaneRotation p3zPlaneProjection
  simp only [p3h_pair_realize_add,p3h_pair_realize_scale]

local notation "n3" => (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))

private theorem p3z_J0 (A : V) : c (J A) n0 = -c A n1 := p3i_pair_J_even o b x ρ A TreeN.zero
private theorem p3z_J1 (A : V) : c (J A) n1 = c A n0 := p3i_pair_J_odd o b x ρ A TreeN.zero
private theorem p3z_J2 (A : V) : c (J A) n2 = -c A n3 := p3i_pair_J_even o b x ρ A n1
private theorem p3z_J3 (A : V) : c (J A) n3 = c A n2 := p3i_pair_J_odd o b x ρ A n1

theorem p3z_quaternion_coeff_zero (a d : TreeR QStar) (A : V) :
    c (T n1 n2 a d A) n0 = -(a*c A n1+d*c A n2) := by
  unfold p3zConjugatedJ
  rw [p3z_plane_rotation_outside o b x ρ n1 n2 n0 (by decide) (by decide)]
  rw [p3z_J0 o b x ρ]
  rw [p3z_plane_rotation_left o b x ρ n1 n2 (by decide),neg_mul,neg_neg]

theorem p3z_quaternion_coeff_one (a d : TreeR QStar) (A : V) :
    c (T n1 n2 a d A) n1 = a*c A n0+d*c A n3 := by
  unfold p3zConjugatedJ
  rw [p3z_plane_rotation_left o b x ρ n1 n2 (by decide),
    p3z_J1 o b x ρ,p3z_J2 o b x ρ,
    p3z_plane_rotation_outside o b x ρ n1 n2 n0 (by decide) (by decide),
    p3z_plane_rotation_outside o b x ρ n1 n2 n3 (by decide) (by decide),mul_neg,neg_neg]

theorem p3z_quaternion_coeff_two (a d : TreeR QStar) (A : V) :
    c (T n1 n2 a d A) n2 = -(a*c A n3)+d*c A n0 := by
  unfold p3zConjugatedJ
  rw [p3z_plane_rotation_right o b x ρ n1 n2 (by decide),
    p3z_J2 o b x ρ,p3z_J1 o b x ρ,
    p3z_plane_rotation_outside o b x ρ n1 n2 n3 (by decide) (by decide),
    p3z_plane_rotation_outside o b x ρ n1 n2 n0 (by decide) (by decide),mul_neg]

theorem p3z_quaternion_coeff_three (a d : TreeR QStar) (A : V) :
    c (T n1 n2 a d A) n3 = a*c A n2+ -(d*c A n1) := by
  unfold p3zConjugatedJ
  rw [p3z_plane_rotation_outside o b x ρ n1 n2 n3 (by decide) (by decide),
    p3z_J3 o b x ρ,p3z_plane_rotation_right o b x ρ n1 n2 (by decide),neg_mul]


theorem p3z_conjugated_pair_outside (i j n : TreeN) (hi : ev n ≠ i) (hj : ev n ≠ j)
    (hi' : TreeN.succ (ev n) ≠ i) (hj' : TreeN.succ (ev n) ≠ j) (a d : TreeR QStar) (A : V) :
    c (T i j a d A) (ev n) = c (J A) (ev n) ∧
      c (T i j a d A) (TreeN.succ (ev n)) = c (J A) (TreeN.succ (ev n)) := by
  constructor
  · unfold p3zConjugatedJ
    rw [p3z_plane_rotation_outside o b x ρ i j (ev n) hi hj,
      p3i_pair_J_even,p3i_pair_J_even,p3z_plane_rotation_outside o b x ρ i j (TreeN.succ (ev n)) hi' hj']
  · unfold p3zConjugatedJ
    rw [p3z_plane_rotation_outside o b x ρ i j (TreeN.succ (ev n)) hi' hj',
      p3i_pair_J_odd,p3i_pair_J_odd,p3z_plane_rotation_outside o b x ρ i j (ev n) hi hj]

theorem p3z_quaternion_tail (n : TreeN) (h0 : n ≠ n0) (h1 : n ≠ n1) (a d : TreeR QStar) (A : V) :
    c (T n1 n2 a d A) (ev n) = c (J A) (ev n) ∧
      c (T n1 n2 a d A) (TreeN.succ (ev n)) = c (J A) (TreeN.succ (ev n)) := by
  have h01 : ev n ≠ n1 := by
    intro he
    have hh := congrArg p3gPairAddress he
    rw [p3g_address_even] at hh
    change (n,false) = (n0,true) at hh
    have hb := congrArg (fun v : TreeN × Bool => v.2) hh
    cases hb
  have h02 : ev n ≠ n2 := by
    intro he
    have hh := congrArg p3gPairAddress he
    rw [p3g_address_even] at hh
    change (n,false) = (n1,false) at hh
    exact h1 (congrArg (fun v : TreeN × Bool => v.1) hh)
  have h11 : TreeN.succ (ev n) ≠ n1 := by
    intro he
    have hh := congrArg p3gPairAddress he
    rw [p3g_address_odd] at hh
    change (n,true) = (n0,true) at hh
    exact h0 (congrArg (fun v : TreeN × Bool => v.1) hh)
  have h12 : TreeN.succ (ev n) ≠ n2 := by
    intro he
    have hh := congrArg p3gPairAddress he
    rw [p3g_address_odd] at hh
    change (n,true) = (n1,false) at hh
    have hb := congrArg (fun v : TreeN × Bool => v.2) hh
    cases hb
  exact p3z_conjugated_pair_outside o b x ρ n1 n2 n h01 h02 h11 h12 a d A

theorem p3z_quaternion_read (a d : TreeR QStar) : c (T n1 n2 a d (u n0)) n2 = d := by
  rw [p3z_quaternion_coeff_two,p3j_unit_offdiag o b x ρ n3 n0 (by decide),
    p3k_unit_coefficient_self,mul_zero,neg_zero,mul_one,zero_add]

theorem p3z_quaternion_not_optimal (a d : TreeR QStar) (hd : a*a+d*d = 𝟙) (hn : d ≠ 𝟘) :
    ¬ p3tCofinalOptimal o b x ρ (T n1 n2 a d) := by
  intro ho
  have ht := p3t_cofinal_transfer_eq o b x ρ (T n1 n2 a d)
    (p3z_conjugated_skew o b x ρ n1 n2 a d)
    (fun A => by rw [p3z_conjugated_pair o b x ρ n1 n2 (by decide) a d hd]; exact TreeR.le_refl _) ho n0 n2
  have hj : J (u n0) = u n1 := p3i_pair_unit_J_odd o b x ρ TreeN.zero
  unfold p3pTransfer at ht
  rw [p3z_quaternion_read,hj,p3j_unit_offdiag o b x ρ n2 n1 (by decide),zero_mul] at ht
  exact hn ((omegaReal_square_eq_zero_iff d).1 ht)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3zPlaneMask
#print axioms LocalStar.Rootless.p3zInducedBits
#print axioms LocalStar.Rootless.p3z_sign_product
#print axioms LocalStar.Rootless.p3z_diagonal_conjugated_bits
#print axioms LocalStar.Rootless.p3z_plane_rotation_minus_one
#print axioms LocalStar.Rootless.p3z_conjugated_minus_one
#print axioms LocalStar.Rootless.p3zPlaneExpr
#print axioms LocalStar.Rootless.p3z_eval_plane
#print axioms LocalStar.Rootless.p3z_quaternion_coeff_zero
#print axioms LocalStar.Rootless.p3z_quaternion_coeff_one
#print axioms LocalStar.Rootless.p3z_quaternion_coeff_two
#print axioms LocalStar.Rootless.p3z_quaternion_coeff_three
#print axioms LocalStar.Rootless.p3z_conjugated_pair_outside
#print axioms LocalStar.Rootless.p3z_quaternion_tail
#print axioms LocalStar.Rootless.p3z_quaternion_read
#print axioms LocalStar.Rootless.p3z_quaternion_not_optimal
