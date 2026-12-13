import Phase3_0101.AnglePersistence
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "R" => omegaHaarCompletion_residual p
local notation "S" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p

theorem p3cz_plane_project (a d : OmegaHaarAnchorIndex) (l r : TreeR QStar) (U : H)
    (hm : OmegaHaarAngleMode p a d l U) (x y : TreeR QStar) :
    P a (omegaHaarSpectralPlane p a d r U x y) = S x U := by
  unfold omegaHaarSpectralPlane
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,hm.1,
    omegaHaarSpectralComplex_mode_transverse p a d r l U hm,
    omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem p3cz_plane_residual (a d : OmegaHaarAnchorIndex) (l r : TreeR QStar) (U : H)
    (hm : OmegaHaarAngleMode p a d l U) (x y : TreeR QStar) :
    R a (omegaHaarSpectralPlane p a d r U x y) = S y (omegaHaarSpectralComplex p a d r U) := by
  change omegaHaarCompletion_difference p (omegaHaarSpectralPlane p a d r U x y)
    (P a (omegaHaarSpectralPlane p a d r U x y)) = _
  rw [p3cz_plane_project p a d l r U hm]
  unfold omegaHaarSpectralPlane
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    add_comm (omegaHaarCompletion_pair p C (S x U)),add_assoc,add_neg_cancel,add_zero]

theorem p3cz_plane_residual_energy (a d : OmegaHaarAnchorIndex) (l r : TreeR QStar) (U : H)
    (hm : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (x y : TreeR QStar) :
    E (R a (omegaHaarSpectralPlane p a d r U x y)) = (y*y)*E U := by
  rw [p3cz_plane_residual p a d l r U hm,omegaHaarCompletion_energy_scale,
    omegaHaarSpectralComplex_mode_energy p a d r l U hm hr]

theorem p3cz_plane_unit_coordinate (a d : OmegaHaarAnchorIndex) (r : TreeR QStar) (U : H) :
    omegaHaarSpectralPlane p a d r U 𝟙 𝟘 = U := by
  unfold omegaHaarSpectralPlane
  rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem p3cz_iterate_angle_plane (a d : OmegaHaarAnchorIndex) (l r : TreeR QStar) (U : H)
    (hm : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (n : TreeN) :
    omegaHaarCompletion_responseIterate p a d n U =
      omegaHaarSpectralPlane p a d r U (r240Powers (r240ModeCoord l r) n).1
        (r240Powers (r240ModeCoord l r) n).2 := by
  have hh := r240_mode_iterate p a d l r U hm hr n r173RotationOne
  rw [r173Rotation_mul_one] at hh
  change omegaHaarCompletion_responseIterate p a d n (omegaHaarSpectralPlane p a d r U 𝟙 𝟘) = _ at hh
  rw [p3cz_plane_unit_coordinate] at hh
  exact hh

theorem p3cz_iterate_angle_leakage (a d : OmegaHaarAnchorIndex) (l r : TreeR QStar) (U : H)
    (hm : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) (n : TreeN) :
    E (R a (omegaHaarCompletion_responseIterate p a d n U)) =
      ((r240Powers (r240ModeCoord l r) n).2*(r240Powers (r240ModeCoord l r) n).2)*E U := by
  rw [p3cz_iterate_angle_plane p a d l r U hm hr n,
    p3cz_plane_residual_energy p a d l r U hm hr]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cz_plane_project

#print axioms LocalStar.Rootless.p3cz_plane_residual

#print axioms LocalStar.Rootless.p3cz_plane_residual_energy

#print axioms LocalStar.Rootless.p3cz_plane_unit_coordinate

#print axioms LocalStar.Rootless.p3cz_iterate_angle_plane

#print axioms LocalStar.Rootless.p3cz_iterate_angle_leakage
