import Phase3_0060.DefectTransport
import Rootless_Global.G636HaarBasedMarkingHolonomy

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
local notation "L" => p3bhLift o b x ρ
local notation "T" => L (p3bhPairShift o b x ρ)
local notation "S" => L (p3bhPairBack o b x ρ)
local notation "D" => (p3iPairMask o b x ρ p3biHeadMask)
local notation "Z" => omegaHaarCompletion_zero o

theorem p3bj_omega_shift_defect (X : H) : p3bjDefect o S T X = R (D (C X)) := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  have h := congrArg (E Y) (p3bi_ambient_defect_split o b x ρ X)
  rw [omegaHaarCompletion_pair_add_right] at h
  unfold p3bjDefect
  rw [omegaHaarCompletion_pair_difference_right,← h,add_assoc,add_neg_cancel,add_zero]

theorem p3bj_omega_shift_defect_twice (X : H) :
    p3bjDefect o (fun Y => S (S Y)) (fun Y => T (T Y)) X =
      omegaHaarCompletion_add o (R (D (C X))) (T (R (D (C (S X))))) := by
  rw [p3bj_defect_comp o S T S T (p3bi_ambient_adjoint o b x ρ),p3bj_omega_shift_defect,p3bj_omega_shift_defect]

theorem p3bj_omega_shift_defect_orthogonal_twice (X Y : H) :
    E (R (D (C X))) (T (R (D (C (S Y))))) = 𝟘 :=
  p3bi_ambient_defect_orthogonal o b x ρ X _

theorem p3bj_rotated_shift_defect (A B : H) (hf : r170OrthonormalFrame o A B)
    (q : r173RotationCoord) (hq : r173RotationUnit q) (X : H) :
    p3bjDefect o
      (fun Y => r174AmbientRotation o A B q (S (r174AmbientRotation o A B (r173RotationInv q) Y)))
      (fun Y => r174AmbientRotation o A B q (T (r174AmbientRotation o A B (r173RotationInv q) Y)))
      (r174AmbientRotation o A B q X) = r174AmbientRotation o A B q (R (D (C X))) := by
  let G := r174AmbientRotation o A B q
  let I := r174AmbientRotation o A B (r173RotationInv q)
  have hg : ∀ Y W, E (G Y) (G W) = E Y W := fun Y W => r174AmbientRotation_pair o A B Y W hf q hq
  have hi : ∀ Y, I (G Y) = Y := fun Y => r174AmbientRotation_inverse o A B Y hf q hq
  have hj : ∀ Y, G (I Y) = Y := by
    intro Y
    dsimp only [G,I]
    rw [r174AmbientRotation_comp o A B Y hf,r173Rotation_mul_inv q hq,r174AmbientRotation_one]
  change p3bjDefect o (fun Y => G (S (I Y))) (fun Y => G (T (I Y))) (G X) = G (R (D (C X)))
  rw [p3bj_defect_transport o S T G I hg hi hj,p3bj_omega_shift_defect]

theorem p3bj_marking_holonomy_realized_zero (v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (F : H → H) (hf : r173Holonomy o v c M F) (X : H) (hx : r173MarkingMember o v c M X)
    (hr : p3hRealized o b x ρ (F X)) : X = Z := by
  have hz : F X = Z := p3bb_marking_intersection_zero o b x ρ v c M (F X) (r173Holonomy_member o v c M F hf X hx) hr
  have he := r173Holonomy_pair o v c M F hf X X hx hx
  rw [hz,omegaHaarCompletion_pair_zero_left] at he
  exact (omegaHaarCompletion_pair_definite o X).mp he.symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bj_omega_shift_defect
#print axioms LocalStar.Rootless.p3bj_omega_shift_defect_twice
#print axioms LocalStar.Rootless.p3bj_omega_shift_defect_orthogonal_twice
#print axioms LocalStar.Rootless.p3bj_rotated_shift_defect
#print axioms LocalStar.Rootless.p3bj_marking_holonomy_realized_zero
