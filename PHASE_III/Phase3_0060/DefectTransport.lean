import Phase3_0059.AmbientShiftLaws

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "A₊" => omegaHaarCompletion_add o
local notation "Δ" => omegaHaarCompletion_difference o

def p3bjDefect (S T : H → H) (X : H) : H := Δ X (T (S X))

theorem p3bj_adjoint_reverse (S T : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) (X Y : H) : E X (T Y) = E (S X) Y := by
  rw [omegaHaarCompletion_pair_comm o X (T Y),ha,omegaHaarCompletion_pair_comm o Y (S X)]

theorem p3bj_adjoint_image_self (S T : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) : R165SelfAdjoint o (fun X => T (S X)) := by
  intro X Y
  change E (T (S X)) Y = E X (T (S Y))
  rw [ha,p3bj_adjoint_reverse o S T ha]

theorem p3bj_adjoint_image_idem (S T : H → H) (hi : ∀ X, S (T X) = X) (X : H) :
    T (S (T (S X))) = T (S X) := by rw [hi]

theorem p3bj_defect_self (S T : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) : R165SelfAdjoint o (p3bjDefect o S T) := by
  intro X Y
  unfold p3bjDefect
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right]
  exact congrArg (fun z : TreeR QStar => E X Y + -z) (p3bj_adjoint_image_self o S T ha X Y)

theorem p3bj_defect_split (S T : H → H) (X : H) : A₊ (p3bjDefect o S T X) (T (S X)) = X := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  unfold p3bjDefect
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,add_assoc,
    add_comm (-(E Y (T (S X)))) (E Y (T (S X))),add_neg_cancel,add_zero]

theorem p3bj_defect_orthogonal (S T : H → H)
    (ht : ∀ X Y, E (T X) (T Y) = E X Y)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) (X Y : H) : E (p3bjDefect o S T X) (T Y) = 𝟘 := by
  unfold p3bjDefect
  rw [omegaHaarCompletion_pair_difference_left,ht,p3bj_adjoint_reverse o S T ha,add_neg_cancel]

theorem p3bj_defect_comp (S T V U : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) (X : H) :
    p3bjDefect o (fun Y => V (S Y)) (fun Y => T (U Y)) X =
      A₊ (p3bjDefect o S T X) (T (p3bjDefect o V U (S X))) := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  unfold p3bjDefect
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_right,p3bj_adjoint_reverse o S T ha Y (Δ (S X) (U (V (S X)))),
    omegaHaarCompletion_pair_difference_right,p3bj_adjoint_reverse o S T ha Y (S X),
    p3bj_adjoint_reverse o S T ha Y (U (V (S X)))]
  rw [add_assoc,← add_assoc (-(E (S Y) (S X))) (E (S Y) (S X)) (-(E (S Y) (U (V (S X))))),
    add_comm (-(E (S Y) (S X))) (E (S Y) (S X)),add_neg_cancel,zero_add]

theorem p3bj_composite_adjoint (S T V U : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) (hb : ∀ X Y, E (U X) Y = E X (V Y)) (X Y : H) :
    E (T (U X)) Y = E X (V (S Y)) := by rw [ha,hb]

theorem p3bj_defect_transport_pair (S T G I : H → H)
    (hg : ∀ X Y, E (G X) (G Y) = E X Y) (hi : ∀ X, I (G X) = X) (X Y : H) :
    E (G Y) (p3bjDefect o (fun Z => G (S (I Z))) (fun Z => G (T (I Z))) (G X)) =
      E Y (p3bjDefect o S T X) := by
  unfold p3bjDefect
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]; dsimp only; rw [hi,hi,hg,hg]

theorem p3bj_defect_transport (S T G I : H → H)
    (hg : ∀ X Y, E (G X) (G Y) = E X Y) (hi : ∀ X, I (G X) = X)
    (hj : ∀ X, G (I X) = X) (X : H) :
    p3bjDefect o (fun Z => G (S (I Z))) (fun Z => G (T (I Z))) (G X) = G (p3bjDefect o S T X) := by
  apply omegaHaarCompletion_pair_ext o
  intro Y
  calc
    _ = E (G (I Y)) (p3bjDefect o (fun Z => G (S (I Z))) (fun Z => G (T (I Z))) (G X)) := by rw [hj Y]
    _ = E (I Y) (p3bjDefect o S T X) := p3bj_defect_transport_pair o S T G I hg hi X (I Y)
    _ = E (G (I Y)) (G (p3bjDefect o S T X)) := (hg _ _).symm
    _ = _ := by rw [hj Y]

theorem p3bj_transport_shift_pair (T G I : H → H)
    (ht : ∀ X Y, E (T X) (T Y) = E X Y) (hg : ∀ X Y, E (G X) (G Y) = E X Y)
    (hj : ∀ X, G (I X) = X) (X Y : H) : E (G (T (I X))) (G (T (I Y))) = E X Y := by
  rw [hg,ht]
  exact (hg (I X) (I Y)).symm.trans (by rw [hj,hj])

theorem p3bj_transport_shift_adjoint (S T G I : H → H)
    (ha : ∀ X Y, E (T X) Y = E X (S Y)) (hg : ∀ X Y, E (G X) (G Y) = E X Y)
    (hj : ∀ X, G (I X) = X) (X Y : H) : E (G (T (I X))) Y = E X (G (S (I Y))) := by
  calc
    _ = E (G (T (I X))) (G (I Y)) := by rw [hj Y]
    _ = E (T (I X)) (I Y) := hg _ _
    _ = E (I X) (S (I Y)) := ha _ _
    _ = E (G (I X)) (G (S (I Y))) := (hg _ _).symm
    _ = _ := by rw [hj X]

def p3bjDefectTwist (S T : H → H) (X Y : H) : TreeR QStar :=
  E X Y + -(omegaRealTwo * E X (p3bjDefect o S T Y))

theorem p3bj_defect_twist_covariance (S T G I : H → H)
    (hg : ∀ X Y, E (G X) (G Y) = E X Y) (hi : ∀ X, I (G X) = X) (X Y : H) :
    p3bjDefectTwist o (fun Z => G (S (I Z))) (fun Z => G (T (I Z))) (G X) (G Y) =
      p3bjDefectTwist o S T X Y := by
  unfold p3bjDefectTwist
  rw [hg,p3bj_defect_transport_pair o S T G I hg hi Y X]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bjDefect
#print axioms LocalStar.Rootless.p3bj_adjoint_reverse
#print axioms LocalStar.Rootless.p3bj_adjoint_image_self
#print axioms LocalStar.Rootless.p3bj_adjoint_image_idem
#print axioms LocalStar.Rootless.p3bj_defect_self
#print axioms LocalStar.Rootless.p3bj_defect_split
#print axioms LocalStar.Rootless.p3bj_defect_orthogonal
#print axioms LocalStar.Rootless.p3bj_defect_comp
#print axioms LocalStar.Rootless.p3bj_composite_adjoint
#print axioms LocalStar.Rootless.p3bj_defect_transport_pair
#print axioms LocalStar.Rootless.p3bj_defect_transport
#print axioms LocalStar.Rootless.p3bj_transport_shift_pair
#print axioms LocalStar.Rootless.p3bj_transport_shift_adjoint
#print axioms LocalStar.Rootless.p3bjDefectTwist
#print axioms LocalStar.Rootless.p3bj_defect_twist_covariance
