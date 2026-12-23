import Det14Retention
import Flow14Flight
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
namespace CNNA.PaperELive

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
variable {p : N} (r : Setup p)
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "S" => ffPairedLateralStep
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "Y" => CNNA.PaperEClock.inlet
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode

variable (f : TreeN → C)

theorem signed_slot (i : Bool) (t a : TreeN) :
    read p r.c i a (caught r f (s (distance r i+t)+a)) = side (f t) i := by
   rw [signed_history,flown]

theorem signed_live_slot (i : Bool) (t a l : TreeN) :
    let b := s (distance r i+t)+a
    read p r.c i a (observe r f (b+l) b).wire = side (f t) i := by
  dsimp only
  rw [actual_receiver]
  exact signed_slot r f i t a

theorem counted_before (i : Bool) (δ : TreeN) (h0 : ∀ t, lt t δ → f t = (𝟘,𝟘))
    {t : TreeN} (ht : L t (distance r i+δ)) : counted r f i t = 𝟘 := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    cases h
    change counted r f i (s t) = 𝟘
    have hz : arrival r (beam r f (s t)) i = 𝟘 := by
      rcases TreeN.le_or_lt (distance r i) t with he|he
      · obtain ⟨v,rfl⟩ := TreeN.exists_of_le he
        have hδ : L (s v) δ := TreeN.le_of_add_le_add_left (show L (distance r i+s v)
            (distance r i+δ) by rw [TreeN.add_succ]; exact ht)
        rw [flown,h0 v (TreeN.lt_of_succ_le hδ)]
        cases i <;> rfl
      · exact dark_before r f i (TreeN.succ_le_of_lt he)
    rw [counted_step,hz,ih (TreeN.le_trans (TreeN.le_succ _) ht),
      PaperETrain.dose,zero_mul,zero_mul,zero_add]

theorem counted_post (n : TreeN) (d : TreeN → TreeN) (i : Bool)
    (δ : TreeN) (h0 : ∀ t, lt t δ → f t = (𝟘,𝟘)) (v : TreeN)
    (h : ∀ t, lt t v → side (f (δ+t)) i = emitted r n d i (s t)) :
    counted r f i (distance r i+(δ+v)) = fluence r n d i v := by
  induction v with
  | nil =>
    rw [show δ + [] = δ from TreeN.add_zero _]
    exact counted_before r f i δ h0 (TreeN.le_refl _)
  | cons b v ih =>
    cases b
    change counted r f i (distance r i+(δ+s v)) =
      PaperETrain.dose (emitted r n d i (s v)) + fluence r n d i v
    rw [TreeN.add_succ,TreeN.add_succ,counted_step,flown,h v (TreeN.lt_of_succ_le (TreeN.le_refl _))]
    exact congrArg (fun y => PaperETrain.dose (emitted r n d i (s v)) + y)
      (ih fun t hl => h t (TreeN.lt_of_succ_le
         (TreeN.le_trans (TreeN.succ_le_of_lt hl) (TreeN.le_succ _))))

theorem live_input (n : TreeN) (d : TreeN → TreeN) (i : Bool)
    (δ : TreeN) (h0 : ∀ t, lt t δ → f t = (𝟘,𝟘)) (t : TreeN)
    (h : ∀ v, lt v t → side (f (δ+v)) i = emitted r n d i (s v)) :
    counted r f i (δ+t) = Y r n d i t := by
  rcases TreeN.le_or_lt (distance r i) t with he|he
  · obtain ⟨v,rfl⟩ := TreeN.exists_of_le he
    rw [← TreeN.add_assoc,TreeN.add_comm δ,TreeN.add_assoc,deposited]
    exact counted_post r f n d i δ h0 v fun t ht =>
      h t (TreeN.lt_of_succ_le (TreeN.le_trans (TreeN.succ_le_of_lt ht) (TreeN.le_add_left _ _)))
  · rw [before r n d i (TreeN.le_of_lt he),TreeN.add_comm]
    exact counted_before r f i δ h0 (TreeN.add_le_add_right _ (TreeN.le_of_lt he))

end CNNA.PaperELive
