import Phase3_0013.SpectralOrientation
import Phase3_0200.FoilNativeFlow
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.FirstBirth
open Energy FTree Ground

local notation "F" => TreeR QStar
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
variable {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex}
variable (D : R252RankData o a d)

theorem conjugate_mul_frame (z : r173RotationCoord) (x y : F) :
    M z (x,-y) = ((M (I z) (x,y)).1,-(M (I z) (x,y)).2) := by
  apply Prod.ext
  · change z.1*x + -(z.2*(-y)) = z.1*x + -((-z.2)*y)
    rw [mul_neg,neg_mul]
  · change z.2*x+z.1*(-y) = -((-z.2)*x+z.1*y)
    rw [mul_neg,neg_mul,neg_add,neg_neg]

theorem commutator_order_in_innovation_frame (x y : F) :
    let z := r240ModeCoord D.l D.r
    omegaHaarCompletion_responseStep o a d (p3mInnovationFrame D x y) =
      p3mInnovationFrame D (M (I z) (x,y)).1 (M (I z) (x,y)).2 := by
  unfold p3mInnovationFrame
  dsimp only
  rw [r240_mode_plane_step o a d D.l D.r D.U D.mode D.norm x (-y),
    conjugate_mul_frame]

theorem chronological_order_in_innovation_frame (x y : F) :
    let z := r240ModeCoord D.l D.r
    omegaHaarCompletion_responseStep o d a (p3mInnovationFrame D x y) =
      p3mInnovationFrame D (M z (x,y)).1 (M z (x,y)).2 := by
  let z := r240ModeCoord D.l D.r
  let v := M z (x,y)
  have h := commutator_order_in_innovation_frame D v.1 v.2
  change omegaHaarCompletion_responseStep o a d (p3mInnovationFrame D v.1 v.2) =
    p3mInnovationFrame D (M (I z) v).1 (M (I z) v).2 at h
  have hz : r173RotationUnit z := r240_mode_coord_unit D.l D.r D.norm
  have hv : M (I z) v = (x,y) := by
    change M (I z) (M z (x,y)) = (x,y)
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (I z) z,
        r173Rotation_mul_inv z hz,r173Rotation_mul_comm r173RotationOne (x,y),
        r173Rotation_mul_one]
  rw [hv] at h
  change omegaHaarCompletion_responseStep o d a (p3mInnovationFrame D x y) =
    p3mInnovationFrame D v.1 v.2
  rw [← h,omegaHaarCompletion_responseStep_inverse]

theorem chronological_double (x y : F) :
    let z := r240ModeCoord D.l D.r
    let R := omegaHaarCompletion_responseStep o d a
    R (R (p3mInnovationFrame D x y)) =
      p3mInnovationFrame D (M (M z z) (x,y)).1 (M (M z z) (x,y)).2 := by
  dsimp only
  rw [chronological_order_in_innovation_frame D x y,
      chronological_order_in_innovation_frame,
      r173Rotation_mul_assoc]

end LocalStar.Rootless.FirstBirth
