import RegrowthEnd
import ConsolidatedRun2.B05DoubledResponseAction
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

theorem twice_release (x : H p) :
    ffDRPPhaseReleaseGate p g (ffDRPPhaseReleaseGate p g x) = x := by
  obtain ⟨hd,hm,hmd,_,_⟩ := ff_drp_phase_release_gram p g
  unfold ffDRPPhaseReleaseGate ffDRPDelayCell
  apply ff_outlet_rank_involutive
  apply ff_outlet_matched_reflection
  · rw [hd,← omegaRealTwo_mul_eq_add,omegaRealHalf_two_mul]
  · exact hm.trans hd.symm
  · exact hmd

def undo (k x : F) (v : H p) :=
  gate p g k x (ffDRPPhaseReleaseGate p g
    (L p (I g).first true (L p (I g).second true v)))

theorem left_undo (k x : F) (v : H p) : undo p g k x (contact p g k x v) = v := by
  unfold undo contact ffDRPPhaseReleaseRound ffPairedLateralStep
  have h (a : FFLateralSite) (y : H p) : L p a true (L p a false y) = y := ff_lateral_limit_inverse p a false y
  rw [h,h,twice_release]
  exact ff_outlet_rank_involutive p _ _ _ (normal_norm p g _)

theorem right_undo (k x : F) (v : H p) : contact p g k x (undo p g k x v) = v := by
  have inv (w : H p) : gate p g k x (gate p g k x w) = w :=
    ff_outlet_rank_involutive p _ _ _ (normal_norm p g _)
  unfold contact undo ffDRPPhaseReleaseRound ffPairedLateralStep
  have h (a : FFLateralSite) (y : H p) : L p a false (L p a true y) = y := ff_lateral_limit_inverse p a true y
  rw [inv,twice_release,h,h]

def wire (k x : F) (v : V p) : V p := (contact p g k x v.1,contact p g k x v.2)

def unwire (k x : F) (v : V p) : V p := (undo p g k x v.1,undo p g k x v.2)

def plus (x y : V p) : V p := (A p x.1 y.1,A p x.2 y.2)

theorem wire_add (k x : F) (v w : V p) :
    wire p g k x (plus p v w) = plus p (wire p g k x v) (wire p g k x w) := by
  simp only [wire,plus,contact_add]

theorem wire_scalar (k x : F) (q : C) (v : V p) :
    wire p g k x (externalScalar p q v) = externalScalar p q (wire p g k x v) := by
  simp only [wire,externalScalar,r169Frame,contact_add,contact_scale]

theorem wire_pair (k x : F) (v w : V p) :
    externalHermitian p (wire p g k x v) (wire p g k x w) = externalHermitian p v w := by
  simp only [externalHermitian_coordinates,wire,contact_pair]

theorem wire_inverse (k x : F) (v : V p) :
    unwire p g k x (wire p g k x v) = v ∧ wire p g k x (unwire p g k x v) = v := by
  simp only [wire,unwire,left_undo,right_undo,and_self]

end CNNA.PaperEUnit
