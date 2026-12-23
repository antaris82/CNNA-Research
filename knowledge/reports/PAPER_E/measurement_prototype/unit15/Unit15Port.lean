import Unit15TRotate
import Rot13Lift
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)

open CNNA.PaperEPrototype CNNA.PaperERotor CNNA.PaperFNativeBinary
open LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
local notation "O" => ffFoilAdjacentCoord o
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => omegaHaarCompletion_responseStep
local notation "W" => ofQ (ffGapAdjacent o)

def turn (a b : F) : C := (O.1*a+O.2*b,O.1*b + -(O.2*a))

theorem same_port (a b : F) : U p X Y (plane p (b,a)) =
    plane p ((turn a b).2,(turn a b).1) := by
  rw [on_plane]
  apply congrArg (plane p)
  apply Prod.ext
  · rfl
  · exact add_comm _ _

theorem read_turn (a b : F) :
    extract p (U p X Y (plane p (b,a))) = ((turn a b).2,(turn a b).1) := by
  rw [same_port,read_plane]

theorem turn_norm (a b : F) :
    (turn a b).1*(turn a b).1+(turn a b).2*(turn a b).2 = a*a+b*b := by
  have ht := r173Rotation_norm_mul O (b,a)
  rw [show r173RotationNorm O = 𝟙 from Transport.control_angle,one_mul] at ht
  unfold r173RotationMul r173RotationNorm at ht
  dsimp only at ht
  rw [add_comm (O.2*b), add_comm (b*b)] at ht
  rw [add_comm]
  exact ht

theorem exchange (a b : F) :
    (turn a b).2*(turn a b).2 + -(b*b) = a*a + -((turn a b).1*(turn a b).1) := by
  apply add_left_cancel (a := (turn a b).1*(turn a b).1)
  rw [← add_assoc,turn_norm,add_assoc,add_neg_cancel,add_zero,add_left_comm,add_neg_cancel,add_zero]

theorem destructive : turn O.1 O.2 = (𝟙,𝟘) := by
  apply Prod.ext
  · exact Transport.control_angle
  · change O.1*O.2 + -(O.2*O.1) = 𝟘
    rw [mul_comm,add_neg_cancel]

theorem constructive : (turn O.1 (-O.2)).1 = W := by
  have hu : O.1*O.1+O.2*O.2=(𝟙:F) := c109_coord_unit o apparatus.out
  have he : O.1*O.1 + -(O.2*O.2) = (O.1*O.1+O.1*O.1)+ -𝟙 := by
    rw [← hu,neg_add,add_assoc,← add_assoc (O.1*O.1) (-(O.1*O.1)),add_neg_cancel,zero_add]
  have hc : (phaseC*phaseC+phaseC*phaseC+ -𝟙)+(phaseC*phaseC+phaseC*phaseC+ -𝟙) = quarterQ := by
    have hh : halfQ*halfQ = quarterQ := by
      calc
        halfQ*halfQ = halfQ*(quarterQ+quarterQ) := by rw [quarter_double]
        _ = quarterQ := by rw [left_distrib,← right_distrib,half_double,one_mul]
    have he : phaseC*phaseC = halfQ+quarterQ*quarterQ := by
      rw [phaseC,neg_mul,mul_neg,neg_neg,threeQuarterQ,right_distrib,left_distrib,
        left_distrib halfQ,hh,mul_comm halfQ quarterQ,add_right_comm,add_assoc,
        add_right_comm (quarterQ*halfQ),← right_distrib,quarter_double,hh,quarter_double,add_comm]
    rw [he,add_add_add_comm halfQ (quarterQ*quarterQ) halfQ (quarterQ*quarterQ),half_double,← right_distrib,quarter_double,add_right_comm 𝟙 (halfQ*quarterQ) (-𝟙),
      add_neg_cancel,zero_add,← right_distrib,half_double,one_mul]
  suffices hh : O.1*O.1 + -(O.2*O.2) + (O.1*O.1 + -(O.2*O.2)) = ofQ quarterQ by
    have hu' := congrArg (fun z : F => J*z) (hh.trans lambda_double.symm)
    rw [left_distrib,← right_distrib,c109_half_double,one_mul,left_distrib,← right_distrib,c109_half_double,one_mul] at hu'
    change O.1*O.1+O.2*(-O.2) = W
    rw [mul_neg,hu']
  rw [he,binary_first,← ofQ_mul,← ofQ_add,← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_add,hc]

theorem bias : (turn O.1 𝟘).2*(turn O.1 𝟘).2 = O.1*O.1*(O.2*O.2) := by
  dsimp only [turn]
  rw [mul_zero,zero_add,neg_mul,mul_neg,neg_neg,mul_mul_mul_comm,mul_comm]

end CNNA.PaperEUnit
