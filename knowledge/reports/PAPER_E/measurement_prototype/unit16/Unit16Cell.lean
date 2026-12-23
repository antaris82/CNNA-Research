import Unit16Triple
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

def orth (v : H p) := D p v (S p (J*B p (R p g) v) (R p g))

theorem stored_part {v : H p} (h : Span p g True v) :
    Stored p g (orth p g v) ∧ lamp p g v = lamp p g (orth p g v) := by
  obtain ⟨a,w,hw,e⟩ := as_split p g h
  have he : J*B p (R p g) v = a := by
    rw [e,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        stored_orthogonal p g hw,add_zero,ready_norm,mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]
  have hw' : orth p g v = w := by
    rw [orth,he,e]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_right_comm,add_neg_cancel,zero_add]
  rw [hw',e]
  refine ⟨hw,?_⟩
  have hz : omegaHaarCompletion_reminimize p (lampCut g) (R p g) = Z p := (ff_drp_phase_release_initial_dark p g).1
  rw [lamp,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      hz,omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_zero_add]
  rfl

theorem snapshot {v : H p} (h : Span p g True v) :
    J*B p (orth p g v) (orth p g v) = lamp p g v := by
  obtain ⟨hs,he⟩ := stored_part p g h
  rw [stored_pair p g hs hs,lampPair,omegaHaarCompletion_pair_self,left_distrib,← right_distrib,
      c109_half_double,one_mul,he]
  rfl

theorem arm_snapshot {v : H p} (h : Span p g True v) (a : F) :
    kernel p o (arm p (orth p g v) a) (arm p (orth p g v) a) = a*a*lamp p g v := by
   unfold kernel
   rw [arm_form,mul_left_comm,snapshot p g h]

end CNNA.PaperEUnit.Exchange
