import Unit16Weak
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.DotActiveDetector CNNA.PaperFNativeBinary CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEUnit.Exchange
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
local notation "O" => ffFoilAdjacentCoord o
local notation "W" => ofQ quarterQ
local notation "Y" => ofQ threeQuarterQ
variable (p : N) (g : FFLateralSite)

theorem scale_balance : W + Y = 𝟙 := by rw [← ofQ_add,quarter_complement,ofQ_one]

theorem retention_pos : 𝟘 < Y := by
  have t := TreeR.add_lt_add_right W c109_half_pos
  rw [zero_add,add_comm J] at t
  rw [Binary.third_quarter]
  exact TreeR.lt_trans Binary.q_pos t

theorem retention_lt : Y < 𝟙 := by
  have t := TreeR.add_lt_add_right Y Binary.q_pos
  rwa [zero_add,scale_balance] at t

theorem level : response W = W := by
  have ht := TreeR.add_lt_add_right W retention_pos
  rw [zero_add,add_comm Y,scale_balance] at ht
  exact r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_of_lt Binary.q_pos) (TreeR.le_of_lt ht)

theorem port_cos : O.1 = -Y := by rw [binary_first,phaseC,ofQ_neg]

theorem port_gain : W = 𝟙 + O.1 := by
  rw [port_cos,← scale_balance,add_assoc,add_neg_cancel,add_zero]

theorem reserve_eq : reserve W = Y := by rw [reserve,level,Binary.v_complement]

theorem sine_pos : 𝟘 < O.2 := by
  rw [binary_second apparatus.out]
  exact TreeR.mul_pos Binary.q_pos r162SqrtSevenReal_pos

theorem sine_eq : amplitude W = O.2 := by
  apply r83C_nonneg_square_root_unique
  · exact prod_nonneg (r84C_sqrtR_nonneg _) (r84C_sqrtR_nonneg _)
  · exact TreeR.le_of_lt sine_pos
  · have e := fraction_complement W
    rw [reserve_eq,← neg_neg Y,← port_cos,neg_mul,mul_neg,neg_neg,add_comm] at e
    unfold amplitude
    rw [mul_mul_mul_comm,r84C_sqrtR_square _ (response_lo _),
      r84C_sqrtR_square _ (second_nonneg W)]
    exact add_left_cancel (e.trans Transport.control_angle.symm)

theorem initial_contact :
    contact p g 𝟙 W (R p g) = A p (S p Y (R p g)) (S p O.2 (Q p g u)) := by
  rw [contact_form,one_mul,reserve_eq,sine_eq]
  rfl

end CNNA.PaperEUnit.Exchange
