import Phase3_0059.ShiftDefect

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
local notation "J" => p3bdGlobalJ o b x ρ
local notation "L" => p3bhLift o b x ρ
local notation "t" => p3bhPairShift o b x ρ
local notation "s" => p3bhPairBack o b x ρ
local notation "T" => L t
local notation "S" => L s
local notation "A₊" => omegaHaarCompletion_add o
local notation "D" => (p3iPairMask o b x ρ p3biHeadMask)
local notation "Z" => omegaHaarCompletion_zero o

theorem p3bi_lift_realized (F : V → V) (A : V) : L F (R A) = R (F A) := by
  have hq : Q (R A) = Z := (p3bf_residual_zero_iff_image o b x ρ _).mpr (p3be_projector_fixed o b x ρ A)
  unfold p3bhLift
  rw [p3bd_component_retract,hq,omegaHaarCompletion_add_zero]

theorem p3bi_ambient_shift_J (X : H) : T (J X) = J (T X) := by
  change T (R (p3hPairJ o b x ρ (C X))) = R (p3hPairJ o b x ρ (C (T X)))
  rw [p3bi_lift_realized,p3bh_lift_component,p3bi_shift_J]

theorem p3bi_ambient_back_J (X : H) : S (J X) = J (S X) := by
  change S (R (p3hPairJ o b x ρ (C X))) = R (p3hPairJ o b x ρ (C (S X)))
  rw [p3bi_lift_realized,p3bh_lift_component,p3bi_back_J]

theorem p3bi_ambient_adjoint (X Y : H) : E (T X) Y = E X (S Y) := by
  rw [p3be_pair_split o b x ρ (T X) Y,p3be_pair_split o b x ρ X (S Y),p3bh_lift_projector,p3bh_lift_projector,p3bh_lift_residual,p3bh_lift_residual]
  change E (R (t (C X))) (R (C Y)) + E (Q X) (Q Y) = E (R (C X)) (R (s (C Y))) + E (Q X) (Q Y)
  rw [show E (R (t (C X))) (R (C Y)) = E (R (C X)) (R (s (C Y))) from p3bi_shift_adjoint o b x ρ (C X) (C Y)]

theorem p3bi_ambient_return (A : V) : P (S (P (T (R A)))) = R A := by
  rw [p3bi_lift_realized o b x ρ t A,p3be_projector_fixed o b x ρ (t A),p3bi_lift_realized o b x ρ s (t A),p3bh_back_shift,p3be_projector_fixed]

theorem p3bi_ambient_shift_preserves_image (A : V) : P (T (R A)) = T (R A) := by
  rw [p3bi_lift_realized,p3be_projector_fixed]

theorem p3bi_ambient_defect_split (X : H) : A₊ (R (D (C X))) (T (S X)) = X := by
  rw [p3bh_lift_comp]
  change A₊ (R (D (C X))) (A₊ (R (t (s (C X)))) (Q X)) = X
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,← add_assoc,← omegaHaarCompletion_pair_add_right,← p3h_pair_realize_add,p3bi_defect_split]
  rw [← omegaHaarCompletion_pair_add_right]; exact congrArg (E Y) (p3be_split o b x ρ X)

theorem p3bi_ambient_defect_orthogonal (X Y : H) : E (R (D (C X))) (T Y) = 𝟘 := by
  rw [p3be_pair_split o b x ρ (R (D (C X))) (T Y),p3be_projector_fixed,p3bh_lift_projector,p3bh_lift_residual]
  have hq : Q (R (D (C X))) = Z := (p3bf_residual_zero_iff_image o b x ρ _).mpr (p3be_projector_fixed o b x ρ _)
  rw [hq,omegaHaarCompletion_pair_zero_left,add_zero]
  exact p3bi_defect_orthogonal o b x ρ (C X) (C Y)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bi_lift_realized
#print axioms LocalStar.Rootless.p3bi_ambient_shift_J
#print axioms LocalStar.Rootless.p3bi_ambient_back_J
#print axioms LocalStar.Rootless.p3bi_ambient_adjoint
#print axioms LocalStar.Rootless.p3bi_ambient_return
#print axioms LocalStar.Rootless.p3bi_ambient_shift_preserves_image
#print axioms LocalStar.Rootless.p3bi_ambient_defect_split
#print axioms LocalStar.Rootless.p3bi_ambient_defect_orthogonal
