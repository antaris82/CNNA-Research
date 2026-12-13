import Phase3_0058.AmbientShift

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "P" => p3bdProjector o b x ρ
local notation "A₊" => omegaHaarCompletion_add o
local notation "Aₛ" => omegaHaarCompletion_scale o
local notation "w" => p3fUnitIncrement o b (x::ρ) TreeN.zero
local notation "t" => OmegaHaarAnchorIndex.root (r249Deep o b b (x::ρ))
local notation "v" => r163EdgeUnit o (omegaParent TreeN.zero t,omegaIncoming TreeN.zero t)
local notation "rot" => r174AmbientRotation o w v
local notation "fr" => r169Frame o w v
local notation "L" => p3bhLift o b x ρ
local notation "T₀" => L (p3bhPairShift o b x ρ)
local notation "S₀" => L (p3bhPairBack o b x ρ)

theorem p3bh_rotation_first (q : r173RotationCoord) : rot q w = fr q.1 q.2 := by
  have hw : fr 𝟙 𝟘 = w := by
    unfold r169Frame
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
  calc
    rot q w = rot q (fr 𝟙 𝟘) := congrArg (rot q) hw.symm
    _ = fr (q.1*𝟙 + -(q.2*𝟘)) (q.2*𝟙+q.1*𝟘) :=
      (r174AmbientRotation_onFrame o w v (p3bh_incoming_frame o b x ρ) q 𝟙 𝟘).trans
        (r173RotationAction_coordinates o w v q (p3bh_incoming_frame o b x ρ) 𝟙 𝟘)
    _ = _ := by simp only [mul_one,mul_zero,neg_zero,add_zero]

theorem p3bh_rotation_second (q : r173RotationCoord) : rot q v = fr (-q.2) q.1 := by
  have hv : fr 𝟘 𝟙 = v := by
    unfold r169Frame
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add]
  calc
    rot q v = rot q (fr 𝟘 𝟙) := congrArg (rot q) hv.symm
    _ = fr (q.1*𝟘 + -(q.2*𝟙)) (q.2*𝟘+q.1*𝟙) :=
      (r174AmbientRotation_onFrame o w v (p3bh_incoming_frame o b x ρ) q 𝟘 𝟙).trans
        (r173RotationAction_coordinates o w v q (p3bh_incoming_frame o b x ρ) 𝟘 𝟙)
    _ = _ := by simp only [mul_zero,mul_one,zero_add]

theorem p3bh_projector_first : P w = w := by
  rw [← p3i_pair_unit_realize o b x ρ TreeN.zero,p3be_projector_fixed]

theorem p3bh_projector_frame (a d : TreeR QStar) : P (fr a d) = Aₛ a w := by
  unfold r169Frame
  rw [p3bd_projector_add,p3bd_projector_scale,p3bd_projector_scale,p3bh_projector_first,
    p3bh_incoming_projector_zero,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem p3bh_rotation_mixed_pair (q : r173RotationCoord) : E (rot q w) (P (rot q v)) = (-q.2)*q.1 := by
  rw [p3bh_rotation_second,p3bh_projector_frame,omegaHaarCompletion_pair_scale_right,p3bh_rotation_first,
    (r174Frame_coord o w v (p3bh_incoming_frame o b x ρ) q.1 q.2).1]

theorem p3bh_left_inverse_obstruction_of_rotation (q : r173RotationCoord) (hq : r173RotationUnit q)
    (hnz : (-q.2)*q.1 ≠ 𝟘) :
    ¬ (∀ (S T : H → H), (∀ Y Z, E (T Y) (T Z) = E Y Z) → (∀ Y, S (T Y) = Y) →
      ∀ A : V, E (R A) (P (S (P (T (R A))))) = E (P (T (R A))) (P (T (R A)))) := by
  let r : r173RotationCoord := (𝟘,𝟙)
  have hr : r173RotationUnit r := by
    change (𝟘 : TreeR QStar)*𝟘+𝟙*𝟙=𝟙
    rw [zero_mul,one_mul,zero_add]
  have hf := p3bh_incoming_frame o b x ρ
  let T : H → H := fun Y => rot q (T₀ (rot r Y))
  let S : H → H := fun Y => rot (r173RotationInv r) (S₀ (rot (r173RotationInv q) Y))
  let B := rot q w
  let S' : H → H := fun Y => A₊ (S Y) (Aₛ (E B Y) w)
  have ht : ∀ X Y, E (T X) (T Y) = E X Y := by
    intro X Y
    dsimp only [T]
    rw [r174AmbientRotation_pair o w v _ _ hf q hq,p3bh_ambient_shift_pair,r174AmbientRotation_pair o w v X Y hf r hr]
  have hi : ∀ Y, S (T Y) = Y := by
    intro Y
    dsimp only [S,T]
    rw [r174AmbientRotation_inverse o w v _ hf q hq,p3bh_ambient_back_shift,r174AmbientRotation_inverse o w v Y hf r hr]
  have hz : ∀ Y, E B (T Y) = 𝟘 := by
    intro Y
    dsimp only [B,T]
    rw [r174AmbientRotation_pair o w v _ _ hf q hq]
    exact p3bh_ambient_shift_first_zero o b x ρ (rot r Y)
  have hi' : ∀ Y, S' (T Y) = Y := by
    intro Y
    dsimp only [S']
    rw [hi,hz,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
  have hrv : rot r w = v := by
    rw [p3bh_rotation_first]
    change fr 𝟘 𝟙 = v
    unfold r169Frame
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,omegaHaarCompletion_zero_add]
  have hTw : T w = rot q v := by
    dsimp only [T]
    rw [hrv,p3bh_ambient_shift_fix_complement o b x ρ v (p3bh_incoming_projector_zero o b x ρ)]
  intro hall
  have ha := hall S T ht hi (p3iPairUnit o b x ρ TreeN.zero)
  have hb := hall S' T ht hi' (p3iPairUnit o b x ρ TreeN.zero)
  rw [p3i_pair_unit_realize] at ha hb
  dsimp only [S'] at hb
  rw [p3bd_projector_add,p3bd_projector_scale,p3bh_projector_first,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,p3f_unit_increment_self,mul_one,ha] at hb
  have hzero : E B (P (T w)) = 𝟘 := by
    apply CRing.add_left_cancel (a := E (P (T w)) (P (T w)))
    rw [hb,add_zero]
  rw [hTw] at hzero
  change E (rot q w) (P (rot q v)) = 𝟘 at hzero
  exact hnz ((p3bh_rotation_mixed_pair o b x ρ q).symm.trans hzero)

end

def p3bhCosQ : QStar := natCast (TreeN.succ (TreeN.succ TreeN.one)) *
  inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))

def p3bhSinQ : QStar := natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) *
  inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))

def p3bhObstructionRotation : r173RotationCoord := (TreeR.ofQ p3bhCosQ,TreeR.ofQ p3bhSinQ)
private theorem p3bh_cos_sin_sq : p3bhCosQ*p3bhCosQ+p3bhSinQ*p3bhSinQ = 𝟙 := by unfold p3bhCosQ p3bhSinQ; rw [mul_mul_mul_comm, mul_mul_mul_comm (natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))), ← right_distrib, show (natCast (TreeN.succ (TreeN.succ TreeN.one)) * natCast (TreeN.succ (TreeN.succ TreeN.one)) + natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) * natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) : QStar) = natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) * natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))) from TOField.le_antisymm (by decide +kernel) (by decide +kernel), mul_mul_mul_comm, mul_inv_cancel' (Ne.symm (TOField.ne_of_lt (TOField.natCast_pos (TreeN.zero_lt_succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))), mul_one]
theorem p3bh_obstruction_rotation_unit : r173RotationUnit p3bhObstructionRotation := by
  change TreeR.ofQ p3bhCosQ * TreeR.ofQ p3bhCosQ + TreeR.ofQ p3bhSinQ * TreeR.ofQ p3bhSinQ = 𝟙
  rw [← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_add,← TreeR.ofQ_one] <;>
    exact congrArg TreeR.ofQ p3bh_cos_sin_sq

theorem p3bh_obstruction_rotation_nonzero : (-p3bhObstructionRotation.2)*p3bhObstructionRotation.1 ≠ 𝟘 := by
  intro h
  change (-TreeR.ofQ p3bhSinQ)*TreeR.ofQ p3bhCosQ = 𝟘 at h
  rw [← TreeR.ofQ_neg,← TreeR.ofQ_mul,← TreeR.ofQ_zero] at h
  exact (TOField.ne_of_lt (show (-p3bhSinQ)*p3bhCosQ < 𝟘 by decide +kernel)) (TreeR.ofQ_injective h)

theorem p3bh_left_inverse_obstruction (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    ¬ (∀ (S T : R174Vector o → R174Vector o),
      (∀ Y Z, omegaHaarCompletion_pair o (T Y) (T Z) = omegaHaarCompletion_pair o Y Z) → (∀ Y, S (T Y) = Y) →
      ∀ A : P3hPairSpace o b x ρ,
        omegaHaarCompletion_pair o (p3hPairRealize o b x ρ A)
          (p3bdProjector o b x ρ (S (p3bdProjector o b x ρ (T (p3hPairRealize o b x ρ A))))) =
        omegaHaarCompletion_pair o (p3bdProjector o b x ρ (T (p3hPairRealize o b x ρ A)))
          (p3bdProjector o b x ρ (T (p3hPairRealize o b x ρ A)))) :=
  p3bh_left_inverse_obstruction_of_rotation o b x ρ p3bhObstructionRotation p3bh_obstruction_rotation_unit p3bh_obstruction_rotation_nonzero

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "P" => p3bdProjector o b x ρ
local notation "Q" => p3beResidual o b x ρ

theorem p3bh_left_inverse_budget_obstruction :
    ¬ (∀ (S T : H → H), (∀ Y Z, E (T Y) (T Z) = E Y Z) → (∀ Y, S (T Y) = Y) →
      ∀ A : V, E (R A) (R A) = E (R A) (P (S (P (T (R A))))) + E (Q (T (R A))) (Q (T (R A)))) := by
  intro h
  apply p3bh_left_inverse_obstruction o b x ρ
  intro S T ht hi A
  have ha := h S T ht hi A
  have hp := (ht (R A) (R A)).symm.trans (p3be_pair_split o b x ρ (T (R A)) (T (R A)))
  exact CRing.add_right_cancel (ha.symm.trans hp)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bh_rotation_first
#print axioms LocalStar.Rootless.p3bh_rotation_second
#print axioms LocalStar.Rootless.p3bh_projector_first
#print axioms LocalStar.Rootless.p3bh_projector_frame
#print axioms LocalStar.Rootless.p3bh_rotation_mixed_pair
#print axioms LocalStar.Rootless.p3bh_left_inverse_obstruction_of_rotation
#print axioms LocalStar.Rootless.p3bhCosQ
#print axioms LocalStar.Rootless.p3bhSinQ
#print axioms LocalStar.Rootless.p3bhObstructionRotation
#print axioms LocalStar.Rootless.p3bh_obstruction_rotation_unit
#print axioms LocalStar.Rootless.p3bh_obstruction_rotation_nonzero
#print axioms LocalStar.Rootless.p3bh_left_inverse_obstruction
#print axioms LocalStar.Rootless.p3bh_left_inverse_budget_obstruction
