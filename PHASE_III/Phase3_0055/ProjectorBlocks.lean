import Phase3_0054.GlobalProjectorMap
import Rootless_Global.G670HaarCompressionDefect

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
local notation "D" => omegaHaarCompletion_difference o
local notation "C" => p3bdComponentMap o b x ρ

def p3beResidual (X : H) : H := D X (P X)

local notation "Q" => p3beResidual o b x ρ

theorem p3be_projector_fixed (A : V) : P (R A) = R A := by
  unfold p3bdProjector
  rw [p3bd_component_retract]

theorem p3be_split (X : H) : omegaHaarCompletion_add o (P X) (Q X) = X := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  unfold p3beResidual
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_left_comm,add_neg_cancel,add_zero]

theorem p3be_projector_residual_zero (X : H) : P (Q X) = omegaHaarCompletion_zero o := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_zero_right, ← p3bd_projector_selfAdjoint o b x ρ Y (Q X),
    omegaHaarCompletion_pair_comm o (P Y) (Q X)]
  exact p3bd_projector_residual o b x ρ X (C Y)

theorem p3be_residual_idem (X : H) : Q (Q X) = Q X := by
  change D (Q X) (P (Q X)) = Q X
  rw [p3be_projector_residual_zero]
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem p3be_residual_projector_zero (X : H) : Q (P X) = omegaHaarCompletion_zero o := by
  change D (P X) (P (P X)) = omegaHaarCompletion_zero o
  rw [p3bd_projector_idem]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem p3be_pair_split (X Y : H) : E X Y = E (P X) (P Y) + E (Q X) (Q Y) :=
  r179Projection_split_pair o P (p3bd_projector_selfAdjoint o b x ρ) (p3bd_projector_idem o b x ρ) X Y

theorem p3be_product_split (S T : H → H)
    (hS : ∀ X Y, S (omegaHaarCompletion_add o X Y) = omegaHaarCompletion_add o (S X) (S Y)) (X : H) :
    P (S (T X)) = omegaHaarCompletion_add o (P (S (P (T X)))) (P (S (Q (T X)))) := by
  calc
    P (S (T X)) = P (S (omegaHaarCompletion_add o (P (T X)) (Q (T X)))) :=
      congrArg (fun Y => P (S Y)) (p3be_split o b x ρ (T X)).symm
    _ = _ := by rw [hS,p3bd_projector_add]

theorem p3be_global_parseval (X : H) :
    TreeR.ConvergesTo (fun n => p3gSquareSum (fun i => E (p3fUnitIncrement o b (x::ρ) i) X) (p3gTwice n)) (E (P X) (P X)) :=
  p3ba_projection_parseval o b x ρ X (C X) (p3bd_component_map_spec o b x ρ X)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3beResidual
#print axioms LocalStar.Rootless.p3be_projector_fixed
#print axioms LocalStar.Rootless.p3be_split
#print axioms LocalStar.Rootless.p3be_projector_residual_zero
#print axioms LocalStar.Rootless.p3be_residual_idem
#print axioms LocalStar.Rootless.p3be_residual_projector_zero
#print axioms LocalStar.Rootless.p3be_pair_split
#print axioms LocalStar.Rootless.p3be_product_split
#print axioms LocalStar.Rootless.p3be_global_parseval
