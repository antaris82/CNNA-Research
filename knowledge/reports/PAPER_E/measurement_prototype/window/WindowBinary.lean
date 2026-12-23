import WindowRun
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFNativeBinary CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFEventWindow CNNA.OmegaTerminalDecision
open CNNA.JointStep
namespace CNNA.PaperEWindow.Binary
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "t1" => TreeN.one
local notation "t2" => s t1
local notation "t3" => s t2
local notation "J" => c109Half
local notation "U" => r173RotationOne
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "R" => r84C_sqrtR
local notation "Q" => ofQ quarterQ
local notation "V" => ofQ threeQuarterQ
local notation "z" => siblingPhase o

def y : F := R V
def e : F := ofQ (eps (t3+t3) (K := QStar))
def steep : F := ofQ (inv (eps ((t3+t3)+t3) (K := QStar)))

theorem half_square : J*J = Q := by
  rw [← halfR_agree,← ofQ_mul]
  exact congrArg ofQ (eps_add t1 t1).symm

theorem half_times (r : F) : J*r+r*J = r := by
  rw [mul_comm r J,← right_distrib,c109_half_double,one_mul]

theorem third_quarter : V = Q+J := by rw [threeQuarterQ,ofQ_add,halfR_agree]

theorem q_pos : (𝟘 : F) < Q := by rw [← ofQ_zero]; exact ofQ_lt_ofQ quarter_pos

theorem q_double : Q + Q = J := by rw [← ofQ_add,quarter_double,halfR_agree]

theorem v_complement : 𝟙 + -Q = V := by
  rw [← ofQ_one,← ofQ_neg,← ofQ_add]
  apply congrArg ofQ
  rw [← quarter_complement,add_comm quarterQ,add_assoc,add_neg_cancel,add_zero]

theorem y_square : y*y = V := by
  apply r84C_sqrtR_square
  rw [third_quarter]
  have u := TreeR.add_le_add (TreeR.le_of_lt q_pos) (TreeR.le_of_lt c109_half_pos)
  rw [zero_add] at u
  exact u

theorem y_lower : J ≤ y := by
  apply TreeR.le_of_not_lt
  intro h
  have a := TreeR.mul_le_mul_of_nonneg_left (r84C_sqrtR_nonneg V) (TreeR.le_of_lt h)
  change y*y ≤ y*J at a
  rw [y_square,mul_comm y J] at a
  have b := TreeR.mul_lt_mul_of_pos_left c109_half_pos h
  have c := TreeR.lt_of_le_of_lt a b
  rw [half_square,third_quarter] at c
  have d := TreeR.add_lt_add_right Q c109_half_pos
  rw [zero_add,add_comm J] at d
  exact TreeR.lt_irrefl _ (TreeR.lt_trans c d)

theorem ratio_binary : ratio o = (y,J) := by
  have ce : contrastRoot o = J := halfR_agree
  have hz : R 𝟘 = 𝟘 := (r84C_sqrtR_unique 𝟘 𝟘
    (TreeR.le_refl _) (TreeR.le_refl _) (zero_mul 𝟘)).symm
  have ho : R 𝟙 = 𝟙 := (r84C_sqrtR_unique 𝟙 𝟙
    (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one) (one_mul 𝟙)).symm
  have hc : collectiveRoot o = 𝟘 := by
    rw [collectiveRoot,gapRoot,ce,c109_half_double,add_neg_cancel,hz,mul_zero]
  have hu : r173RotationInv (mode 𝟘) = U := by
    unfold r173RotationInv mode
    dsimp only
    rw [zero_mul,neg_zero,add_zero,ho]
    rfl
  rw [ratio,hc,hu,r173Rotation_mul_one,mode,ce,half_square,v_complement]
  rfl

theorem phase_binary : z = (-J,y) := by
  have hy : csq (y,J) = (J,y) := by
    unfold csq r173RotationMul
    dsimp only
    rw [y_square,half_square,third_quarter,add_comm Q,add_assoc,add_neg_cancel,add_zero,half_times]
  rw [siblingPhase,ratio_binary,hy]
  unfold csq r173RotationMul
  dsimp only
  rw [y_square,half_square,third_quarter,neg_add,← add_assoc,add_neg_cancel,zero_add,
    add_comm (y*J),half_times]

theorem phase_score : complementaryWeight z = (𝟙+y)*J := by
  rw [phase_binary]
  unfold complementaryWeight csq r173RotationMul
  dsimp only
  rw [mul_neg,neg_mul,← neg_add,neg_neg,add_comm (y*J),half_times]

theorem book_initial : rightRead o o = 𝟘 ∧ rightRead o t1 = (𝟙 + -e)*J ∧
    rightRead o t2 = (𝟙 + -e)*e*((𝟙+y)*J) + (𝟙 + -e)*J := by
  have f : outletPhase U z o = U := r173Rotation_mul_one U
  have g : outletPhase U z t1 = z := by
    change M U (P z (s o)) = _
    rw [r240_power_succ,show P z o = U from rfl,r173Rotation_mul_one,
        r173Rotation_mul_comm,r173Rotation_mul_one]
  have h : complementaryWeight U = J := by
    change (𝟙 + -(𝟘*𝟙+𝟙*𝟘))*J = _
    rw [zero_mul,mul_zero,zero_add,neg_zero,add_zero,one_mul]
  refine ⟨rfl,?_,?_⟩
  · rw [(read_model o t1).2]
    change outletMass (nativeOutletSurvival o) o * complementaryWeight (outletPhase U z o) + 𝟘 = _
    rw [add_zero,f,h,native_outlet_smallest_arity.1]
    rfl
  · rw [(read_model o t2).2]
    change outletMass (nativeOutletSurvival o) t1 * complementaryWeight (outletPhase U z t1) +
      (outletMass (nativeOutletSurvival o) o * complementaryWeight (outletPhase U z o) + 𝟘) = _
    rw [add_zero,f,h,g,phase_score,native_outlet_smallest_arity.1,
      native_outlet_smallest_arity.2.1]
    rfl

end CNNA.PaperEWindow.Binary
