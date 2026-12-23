import Pilot12Run
import RESEARCH_R237_GENESIS_DYNAMICS.R237_DiscreteMotion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEPrototype
open LocalStar.Rootless.RegisterExistingComplex LocalStar.Rootless.PortBridge
open CNNA.PaperEPilot
namespace CNNA.PaperEAction
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "R" => ffFoilAdjacentCoord o
local notation "T" => omegaRealTwo
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 560000
set_option maxRecDepth 8192

abbrev J (p : N) := omegaHaarSpectralComplex p X Y (ffFoilAdjacentNormalizer o)
abbrev comm (p : N) := omegaHaarCompletion_commutator p X Y

theorem primitive : R = (r234Cos,r234Sin) := by
  apply Prod.ext
  · rw [binary_first,r234_cos_dyadic]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) (by decide +kernel))
  · rw [binary_second apparatus.out,r234_sin_explicit]
    rfl

theorem quarter (p : N) (x y : F) : J p (port p x y) = port p (-y) x :=
  omegaHaarSpectralPlane_complex p X Y _ (ffRecordAngle apparatus u) _
    (ff_record_foreign_angle_mode p apparatus u (TreeN.zero_le u)) (port_normalizer apparatus) x y

theorem rotor (p : N) (x y : F) : blade p (port p x y) =
    port p (r234Cos*x + -(r234Sin*y)) (r234Sin*x+r234Cos*y) := by
  have hh : blade p (port p x y) =
      port p (r173RotationMul R (x,y)).1 (r173RotationMul R (x,y)).2 :=
    port_native_rotor p apparatus x y
  rw [primitive] at hh
  exact hh

/-- Coordinate transfer restricted to the witness plane. Its extension on
    the orthogonal complement is zero, so it is isometric only on the plane. -/
def lift (p : N) (v : H p) := port p (B p v (r229Witness p)) (B p v (r230V p))

theorem lift_plane (p : N) (x y : F) :
    lift p (r230Plane p x y) = port p x y := by
  have ha := r230_plane_injective p _ _ x y (r230_support_on_plane p x y)
  rw [r229MiddleCoefficient,r230SecondCoefficient,r230_inverse_energy_one,one_mul,one_mul] at ha
  rw [lift,ha.1,ha.2]

theorem isometry (p : N) (x y a b : F) :
    B p (lift p (r230Plane p x y)) (lift p (r230Plane p a b)) =
    B p (r230Plane p x y) (r230Plane p a b) := by
  rw [lift_plane,lift_plane,port_inner]
  have hv := r169Frame_pair p (r229Witness p) (r230V p) 𝟙 𝟙 (r230_W_pair_one p)
    (r230_V_pair_one p) ((omegaHaarCompletion_pair_comm p _ _).trans (r230_reversed_frame p).2.2) x y a b
  rw [one_mul,one_mul] at hv
  exact hv.symm

theorem intertwines (p : N) (x y : F) :
    let v := r230Plane p x y
    lift p (r234T p v) = blade p (lift p v) ∧ lift p (r230J p v) = J p (lift p v) := by
  dsimp only
  rw [r234_T_plane,r230_J_plane,lift_plane,lift_plane,lift_plane,rotor,quarter]
  exact ⟨rfl,rfl⟩

theorem lift_add (p : N) (v w : H p) : lift p (A p v w) = A p (lift p v) (lift p w) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [lift,port,omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,right_distrib]
  exact add_add_add_comm _ _ _ _

theorem lift_scale (p : N) (r : F) (v : H p) : lift p (W p r v) = W p r (lift p v) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  simp only [lift,port,omegaHaarSpectralPlane,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,mul_assoc,left_distrib]

theorem transfer (p : N) (n : TreeN) :
    lift p (r235Iter p n (r230Plane p 𝟙 𝟘)) = pilot p n := by
  induction n with
  | nil => exact lift_plane p 𝟙 𝟘
  | cons j n ih =>
    cases j
    let v := r235Iter p n (r230Plane p 𝟙 𝟘)
    change lift p (r234T p v) = blade p (pilot p n)
    rw [← ih]
    obtain ⟨x,y,h⟩ := r237_iter_plane_exists p n 𝟙 𝟘
    unfold v
    rw [h]
    exact (intertwines p x y).1

theorem oscillator (p : N) (n : TreeN) :
    A p (pilot p (s (s n))) (pilot p n) = W p (T*r234Cos) (pilot p (s n)) := by
  have h := congrArg (lift p) (r237_oscillator_iterate p n 𝟙 𝟘)
  rwa [lift_add,lift_scale,transfer,transfer,transfer] at h

end CNNA.PaperEAction
