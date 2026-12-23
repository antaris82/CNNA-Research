import Unit15DSigned
import Flow14Capture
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

def signal (x : H p) := modeAt (cell p r.c x r.z) i

theorem signal_in (t : F) : signal r i (incoming r i t) = t*probe := by
  rw [signal,incoming,launch_equal]
  cases i <;> rfl

theorem signal_add (x y : H p) : signal r i (A p x y) = signal r i x + signal r i y := by
  unfold signal
  rw [read_add]
  cases i <;> rfl

theorem probe_inverse : ∃ h : F, probe*h=𝟙 := by
  have hp := TreeR.mul_pos price_pos c109_half_pos
  have hq : 𝟘 < quarter := TreeR.mul_pos hp c109_half_pos
  have ht := TreeR.add_lt_add_right quarter hp
  rw [zero_add,← two_quarters] at ht
  have ha : 𝟘 < amount := TreeR.lt_trans hq ht
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr ha : TreeR.RApart amount 𝟘)
  refine ⟨probe*(T*d),?_⟩
  rw [← mul_assoc,← mul_assoc]
  rw [← probe_dose] at hd
  exact hd

def axis (h : F) (x : H p) := T * (signal r i x * h)

def fitted (h : F) (x y : H p) := ofQ fifthQ * (axis r i h x * axis r i h y)

theorem axis_add (h : F) (x y : H p) :
    axis r i h (A p x y) = axis r i h x + axis r i h y := by
  unfold axis
  rw [signal_add,right_distrib (signal r i x),left_distrib]

theorem fitted_positive (h : F) : Positive (fitted r i h) := by
  constructor
  · intro x
    have hp : (𝟘:F) < ofQ fifthQ := by
      rw [← ofQ_zero]
      exact ofQ_lt_ofQ (TOField.inv_pos five_pos)
    exact r84C_mul_nonneg (TreeR.le_of_lt hp) (omegaReal_square_nonneg _)
  · intro x y z
    unfold fitted
    rw [axis_add,right_distrib,left_distrib]
  · intro x y z
    unfold fitted
    rw [axis_add,left_distrib,left_distrib]

theorem calibrated (h : F) (hh : probe*h=𝟙) (t : F) :
    fitted r i h (incoming r i t) (incoming r i t) = ofQ fifthQ*((T*t)*(T*t)) := by
  rw [fitted,axis,signal_in,mul_assoc t,hh,mul_one]

theorem sharp :
    ∃ e : H p → H p → F, Positive e ∧
      let y := fun t => e (incoming r i t) (incoming r i t)
      y (-J) = ofQ fifthQ ∧ y J = ofQ fifthQ ∧ y 𝟙 + ofQ fifthQ = 𝟙 := by
  obtain ⟨h,hh⟩ := probe_inverse
  refine ⟨fitted r i h,fitted_positive r i h,?_⟩
  dsimp only
  rw [calibrated r i h hh,calibrated r i h hh,calibrated r i h hh,
     mul_neg T J,right_distrib,one_mul,c109_half_double,neg_mul,one_mul,neg_neg,one_mul,mul_one,mul_one]
  refine ⟨rfl,rfl,?_⟩
  have h4 : T*T=ofQ fourQ := by rw [fourQ,twoQ,ofQ_mul,ofQ_add,ofQ_one]
  rw [h4,mul_comm,← ofQ_mul,← ofQ_add]
  have he : fourQ*fifthQ + fifthQ = 𝟙 := by
    have ht := fifth_inverse
    rwa [fiveQ,right_distrib,one_mul] at ht
  rw [he,ofQ_one]

end CNNA.PaperEUnit.Detector
