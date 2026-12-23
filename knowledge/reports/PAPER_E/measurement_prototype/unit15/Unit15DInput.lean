import Unit15DDose
import Det14Margin
import ConsolidatedR85.HaarEnergyNorm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
open CNNA.PaperELive
namespace CNNA.PaperEUnit.Detector

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode
local notation "D" => omegaHaarCompletion_difference
local notation "R" => omegaHaarCompletion_reminimize
local notation "J" => c109Half
local notation "T" => (𝟙+𝟙:F)
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Q" => PE.one
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "norm" => r85D_energyNorm
variable {p q z : N}
variable (r : Setup p) (i : Bool)
local notation "doseOf" => CNNA.PaperETrain.dose

def feed (i : Bool) (t : F) : TreeN → C
  | [] => rayMode i probe
  | [_] => rayMode i (t * probe)
  | _::_::_ => (𝟘,𝟘)

def incoming (t : F) : H p :=
  PaperELive.inject r (caught r (feed i t) u) (feed i t u)

theorem same_prefix (t : F) : caught r (feed i t) u = caught r (feed i 𝟘) u := rfl

theorem affine : Mid (incoming r i) := by
  apply omegaHaarCompletion_pair_ext
  intro w
  unfold incoming
  rw [same_prefix r i 𝟙,same_prefix r i J]
  have proj (b : F) : B p w (atom p r.c r.z (feed i b u)) =
      b * B p w (atom p r.c r.z (rayMode i probe)) := by
    change B p w (atom p r.c r.z (rayMode i (b*probe))) = _
    cases i <;> simp only [atom,rayMode,Bool.false_eq_true,ite_false,ite_true,r169Frame,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      zero_mul,zero_add,add_zero,mul_assoc]
  simp only [PaperELive.inject,omegaHaarCompletion_pair_add_right,proj,one_mul,zero_mul,add_zero]
  rw [add_add_add_comm _ (_*_ ) _ (_*_),← right_distrib,c109_half_double,one_mul,add_assoc]

theorem precontact (t : F) : counted r (feed i t) i (distance r i) = 𝟘 :=
  counted_before r (feed i t) i o (fun v hv => False.elim (TreeN.not_lt_zero v hv))
     (by rw [TreeN.add_zero]; exact TreeN.le_refl _)

theorem measured (t : F) (v : TreeN) :
    counted r (feed i t) i (s (distance r i+v)) =
       doseOf (side (feed i t v) i) + counted r (feed i t) i (distance r i+v) := by
  rw [counted_step,flown]

theorem first_bank (t : F) :
    counted r (feed i t) i (s (distance r i)) = amount := by
  have h := measured r i t o
  rw [TreeN.add_zero,precontact,add_zero] at h
  have hv : side (feed i t o) i = probe := by cases i <;> rfl
  rwa [hv,probe_dose] at h

theorem second_bank (t : F) :
    counted r (feed i t) i (s (s (distance r i))) = balance t := by
  have h := measured r i t (s o)
  rw [TreeN.add_succ,TreeN.add_zero,first_bank] at h
  have hv : side (feed i t (s o)) i = t*probe := by cases i <;> rfl
  rw [hv,← probe_dose] at h
  exact h
end CNNA.PaperEUnit.Detector
