import Phase3_0058.PairShift
import Phase3_0048.EdgeCarrierBridge

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => omegaHaarCompletion_pair o
local notation "R" => p3hPairRealize o b x ρ
local notation "C" => p3bdComponentMap o b x ρ
local notation "P" => p3bdProjector o b x ρ
local notation "Q" => p3beResidual o b x ρ
local notation "Z" => omegaHaarCompletion_zero o
local notation "A₊" => omegaHaarCompletion_add o
local notation "w" => p3fUnitIncrement o b (x::ρ) TreeN.zero

def p3bhLift (F : V → V) (X : H) : H := A₊ (R (F (C X))) (Q X)

local notation "L" => p3bhLift o b x ρ

theorem p3bh_lift_projector (F : V → V) (X : H) : P (L F X) = R (F (C X)) := by
  unfold p3bhLift
  rw [p3bd_projector_add,p3be_projector_fixed,p3be_projector_residual_zero,omegaHaarCompletion_add_zero]

theorem p3bh_lift_residual (F : V → V) (X : H) : Q (L F X) = Q X := by
  change omegaHaarCompletion_difference o (L F X) (P (L F X)) = Q X
  rw [p3bh_lift_projector]
  unfold p3bhLift
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,add_right_comm,add_neg_cancel,zero_add]

theorem p3bh_lift_component (F : V → V) (X : H) : C (L F X) = F (C X) := by
  apply p3h_pair_realize_injective o b x ρ
  exact p3bh_lift_projector o b x ρ F X

theorem p3bh_lift_comp (F G : V → V) (X : H) : L F (L G X) = L (fun A => F (G A)) X := by
  change A₊ (R (F (C (L G X)))) (Q (L G X)) = A₊ (R (F (G (C X)))) (Q X)
  rw [p3bh_lift_component,p3bh_lift_residual]

theorem p3bh_lift_pair (F : V → V) (hf : ∀ A B, E (R (F A)) (R (F B)) = E (R A) (R B)) (X Y : H) :
    E (L F X) (L F Y) = E X Y := by
  rw [p3be_pair_split o b x ρ (L F X) (L F Y),p3bh_lift_projector,p3bh_lift_projector,p3bh_lift_residual,p3bh_lift_residual,hf]
  exact (p3be_pair_split o b x ρ X Y).symm

theorem p3bh_lift_left_inverse (S T : V → V) (hi : ∀ A, S (T A) = A) (X : H) : L S (L T X) = X := by
  rw [p3bh_lift_comp]
  change A₊ (R (S (T (C X)))) (Q X) = X
  rw [hi]
  exact p3be_split o b x ρ X

local notation "T" => L (p3bhPairShift o b x ρ)
local notation "S" => L (p3bhPairBack o b x ρ)

theorem p3bh_ambient_shift_pair (X Y : H) : E (T X) (T Y) = E X Y :=
  p3bh_lift_pair o b x ρ _ (p3bh_shift_pair o b x ρ) X Y

theorem p3bh_ambient_back_shift (X : H) : S (T X) = X :=
  p3bh_lift_left_inverse o b x ρ _ _ (p3bh_back_shift o b x ρ) X

theorem p3bh_ambient_shift_first_zero (X : H) : E w (T X) = 𝟘 := by
  have hw := p3i_pair_unit_realize o b x ρ TreeN.zero
  have hq : E w (Q X) = 𝟘 := by
    rw [← hw,omegaHaarCompletion_pair_comm]
    exact p3bd_projector_residual o b x ρ X _
  unfold p3bhLift
  rw [omegaHaarCompletion_pair_add_right,hq,add_zero]
  exact p3bh_shift_zero o b x ρ (C X)

theorem p3bh_ambient_shift_not_surjective : ¬ Function.Surjective T := by
  intro h
  obtain ⟨X,hX⟩ := h w
  have hz := p3bh_ambient_shift_first_zero o b x ρ X
  rw [hX,p3f_unit_increment_self] at hz
  exact TreeR.zero_ne_one hz.symm

theorem p3bh_pair_shift_zero_vector : p3bhPairShift o b x ρ (p3hPairZero o b x ρ) = p3hPairZero o b x ρ := by
  apply (p3h_pair_E_definite o b x ρ _).mp
  change E (R (p3bhPairShift o b x ρ (p3hPairZero o b x ρ))) (R (p3bhPairShift o b x ρ (p3hPairZero o b x ρ))) = 𝟘
  rw [p3bh_shift_pair,p3h_pair_realize_zero,omegaHaarCompletion_pair_zero_left]

theorem p3bh_ambient_shift_fix_complement (X : H) (hX : P X = Z) : T X = X := by
  have hC : C X = p3hPairZero o b x ρ := by
    apply p3h_pair_realize_injective o b x ρ
    rw [p3h_pair_realize_zero]
    exact hX
  have hQ : Q X = X := by
    change omegaHaarCompletion_difference o X (P X) = X
    rw [hX]
    apply omegaHaarCompletion_pair_ext o
    intro Y
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  unfold p3bhLift
  rw [hC,p3bh_pair_shift_zero_vector,p3h_pair_realize_zero,hQ,omegaHaarCompletion_zero_add]

local notation "t" => OmegaHaarAnchorIndex.root (r249Deep o b b (x::ρ))
local notation "v" => r163EdgeUnit o (omegaParent TreeN.zero t,omegaIncoming TreeN.zero t)

theorem p3bh_incoming_orthogonal (A : V) : E (R A) v = 𝟘 := p3ax_pair_incoming_zero o b x ρ A

theorem p3bh_incoming_projector_zero : P v = Z := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [← p3bd_projector_selfAdjoint o b x ρ Y v,omegaHaarCompletion_pair_zero_right]
  exact p3bh_incoming_orthogonal o b x ρ (C Y)

theorem p3bh_incoming_frame : r170OrthonormalFrame o w v := by
  refine ⟨p3f_unit_increment_self o b x ρ _,r163EdgeUnit_pair_self o _,?_⟩
  rw [omegaHaarCompletion_pair_comm,← p3i_pair_unit_realize o b x ρ TreeN.zero]
  exact p3bh_incoming_orthogonal o b x ρ _

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bhLift
#print axioms LocalStar.Rootless.p3bh_lift_projector
#print axioms LocalStar.Rootless.p3bh_lift_residual
#print axioms LocalStar.Rootless.p3bh_lift_component
#print axioms LocalStar.Rootless.p3bh_lift_comp
#print axioms LocalStar.Rootless.p3bh_lift_pair
#print axioms LocalStar.Rootless.p3bh_lift_left_inverse
#print axioms LocalStar.Rootless.p3bh_ambient_shift_pair
#print axioms LocalStar.Rootless.p3bh_ambient_back_shift
#print axioms LocalStar.Rootless.p3bh_ambient_shift_first_zero
#print axioms LocalStar.Rootless.p3bh_ambient_shift_not_surjective
#print axioms LocalStar.Rootless.p3bh_pair_shift_zero_vector
#print axioms LocalStar.Rootless.p3bh_ambient_shift_fix_complement
#print axioms LocalStar.Rootless.p3bh_incoming_orthogonal
#print axioms LocalStar.Rootless.p3bh_incoming_projector_zero
#print axioms LocalStar.Rootless.p3bh_incoming_frame
