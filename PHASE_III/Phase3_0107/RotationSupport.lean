import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport
import Rootless_Global.G568HaarResponseCovariance

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex}
local notation "B" => omegaHaarCompletion_pair o
local notation "P" => omegaHaarCompletion_reminimize o
local notation "sub" => omegaHaarCompletion_difference o
local notation "Z" => omegaHaarCompletion_zero o

theorem p3de_J_image_left (D : R252RankData o a d) (X : R174Vector o) :
    r252J D (sub X (P a X)) = P a (r252J D X) := by
  rw [omegaHaarSkewOperator_difference o (r252J D) (omegaHaarSpectralComplex_skew o a d D.r)]
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_difference_right]
  have he := congrArg (B Y) (r252_offdiag_P D X)
  change B Y (r252J D X) = B Y (omegaHaarCompletion_add o (P a (r252J D X)) (r252J D (P a X))) at he
  rw [omegaHaarCompletion_pair_add_right] at he
  rw [he,add_assoc,add_neg_cancel,add_zero]

theorem p3de_J_image_right (D : R252RankData o a d) (X : R174Vector o) :
    r252J D (sub X (P d X)) = P d (r252J D X) := by
  rw [omegaHaarSkewOperator_difference o (r252J D) (omegaHaarSpectralComplex_skew o a d D.r)]
  apply omegaHaarCompletion_pair_ext o
  intro Y
  rw [omegaHaarCompletion_pair_difference_right]
  have he := congrArg (B Y) (r252_offdiag_Q D X)
  change B Y (r252J D X) = B Y (omegaHaarCompletion_add o (P d (r252J D X)) (r252J D (P d X))) at he
  rw [omegaHaarCompletion_pair_add_right] at he
  rw [he,add_assoc,add_neg_cancel,add_zero]

theorem p3de_plane_left (D : R252RankData o a d) (x y : TreeR QStar) :
    ∃ s t : TreeR QStar, P a (r252Plane D x y) = r252Plane D s t := by
  obtain ⟨X,hX⟩ := (r252_J_image D (r252Plane D x y)).mpr ⟨x,y,rfl⟩
  apply (r252_J_image D _).mp
  exact ⟨sub X (P a X), (p3de_J_image_left D X).trans (congrArg (P a) hX)⟩

theorem p3de_plane_right (D : R252RankData o a d) (x y : TreeR QStar) :
    ∃ s t : TreeR QStar, P d (r252Plane D x y) = r252Plane D s t := by
  obtain ⟨X,hX⟩ := (r252_J_image D (r252Plane D x y)).mpr ⟨x,y,rfl⟩
  apply (r252_J_image D _).mp
  exact ⟨sub X (P d X), (p3de_J_image_right D X).trans (congrArg (P d) hX)⟩

theorem p3de_complement_square (D : R252RankData o a d) (X : R174Vector o) (h : r252Support D X = Z) :
    omegaHaarCompletion_responseStep o a d (omegaHaarCompletion_responseStep o a d X) = X := by
  apply (omegaHaarCompletion_responseStep_square_fixed_iff o a d X).mpr
  have hz : r252J D X = Z := by
    rw [← r252_J_support D X,h]
    unfold r252J omegaHaarSpectralComplex
    rw [show omegaHaarCompletion_commutator o a d Z = Z from by
      unfold omegaHaarCompletion_commutator
      simp only [omegaHaarCompletion_reminimize_zero]
      exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl,
      omegaHaarCompletion_scale_zeroVector]
  rw [r252_C_from_J D X,hz,omegaHaarCompletion_scale_zeroVector]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3de_J_image_left
#print axioms LocalStar.Rootless.p3de_J_image_right
#print axioms LocalStar.Rootless.p3de_plane_left
#print axioms LocalStar.Rootless.p3de_plane_right
#print axioms LocalStar.Rootless.p3de_complement_square
