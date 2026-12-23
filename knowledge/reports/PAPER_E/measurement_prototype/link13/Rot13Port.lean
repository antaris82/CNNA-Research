import Orientation
import ScreenRegister

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEPrototype CNNA.PaperETemporal CNNA.PaperEScreen CNNA.NullScreen
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperERotor

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "V" => R175Coordinates
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "G" => ffDRPRecordGain apparatus u
local notation "P" => omegaHaarCompletion_pair
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => omegaHaarCompletion_responseIterate
local notation "R" => ffFoilAdjacentNormalizer o

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def plane (p : N) (q : C) := port p q.1 q.2
def J (p : N) := omegaHaarSpectralComplex p A B R
def axis (p : N) := omegaHaarCompletion_reflection p A
def diagonal (p : N) := omegaHaarSpectralSecondReflection p A B R

theorem read_plane (p : N) (q : C) : extract p (plane p q) = q := extract_port _ _ _

theorem J_plane (p : N) (q : C) : J p (plane p q) = plane p (-q.2,q.1) :=
  Orientation.port_action p q.1 q.2

theorem point_J (p : N) (q : C) :
    move quarter ray ray quarter_ray (point q) = point (extract p (J p (plane p q))) := by
  rw [J_plane,read_plane]
  exact quarter_point q

theorem on_plane (p : N) (q : C) : U p A B (plane p q) = plane p (M O q) :=
  port_native_rotor p apparatus _ _

theorem axis_plane (p : N) (q : C) : axis p (plane p q) = plane p (I q) :=
  omegaHaarSpectralPlane_reflection p A B R (ffRecordAngle apparatus u)
    (ffLateralOut p apparatus o)
    (ff_record_foreign_angle_mode p apparatus u (TreeN.le_of_lt (TreeN.lt_succ_self _))) _ _

theorem diagonal_plane (p : N) (q : C) : diagonal p (plane p q) = plane p (q.2,q.1) :=
  omegaHaarSpectralPlane_second p A B R (ffRecordAngle apparatus u)
    (ffLateralOut p apparatus o)
    (ff_record_foreign_angle_mode p apparatus u (TreeN.le_of_lt (TreeN.lt_succ_self _)))
    (port_normalizer apparatus) _ _

def test (p : N) (d : C) (x : H p) :=
  omegaHaarCompletion_add p (omegaHaarCompletion_scale p d.1 (axis p x))
    (omegaHaarCompletion_scale p d.2 (diagonal p x))

theorem test_plane (p : N) (d q : C) :
    test p d (plane p q) = plane p (M d (I q)) := by
  rw [test,axis_plane,diagonal_plane]
  apply omegaHaarCompletion_pair_ext p
  intro x
  unfold plane port
  simp only [omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,r173RotationMul,r173RotationInv,mul_neg,neg_neg]
  rw [left_distrib,left_distrib,add_add_add_comm,right_distrib,right_distrib,
    mul_assoc,mul_assoc,mul_assoc,add_comm (d.1*(-q.2 * _)),← mul_assoc d.1 (-q.2),mul_neg d.1]

theorem test_ext (p : N) (d e : C) (he : ∀ q, test p d (plane p q) = test p e (plane p q)) :
    d = e := by
  have hh := congrArg (extract p) (he r173RotationOne)
  have ho : I r173RotationOne = r173RotationOne := by
    unfold r173RotationInv r173RotationOne
    rw [neg_zero]
  rwa [test_plane,test_plane,ho,r173Rotation_mul_one,r173Rotation_mul_one,read_plane,read_plane] at hh

theorem bar_mul (v q : C) : I (M v q) = M (I v) (I q) := by
  simp only [r173RotationInv,r173RotationMul,neg_add,neg_mul,mul_neg,neg_neg]

theorem conjugate (v d q : C) (hv : r173RotationUnit v) :
    M v (M d (I q)) = M (M (M v v) d) (I (M v q)) := by
  rw [bar_mul,r173Rotation_mul_assoc (M v v),← r173Rotation_mul_assoc d,
    r173Rotation_mul_comm d (I v),r173Rotation_mul_assoc (I v),
    ← r173Rotation_mul_assoc (M v v),r173Rotation_mul_assoc v v,
    r173Rotation_mul_inv v hv,r173Rotation_mul_one]

/-- Every phase iterate transports the full family of real, signed quadratic tests. -/
theorem native_winding (p : N) (d q : C) (k : TreeN) :
    W p A B k (test p d (plane p q)) =
    test p (M (M (z k) (z k)) d) (W p A B k (plane p q)) := by
  rw [test_plane]
  have hw (v : C) : W p A B k (plane p v) = plane p (M (z k) v) := free p v k
  rw [hw,hw,test_plane,conjugate (z k) d q (CNNA.PaperFNativeBinary.phase_unit apparatus.out k)]

end CNNA.PaperERotor
