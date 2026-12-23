import Live14Device
import Det14Clock
import Det14Freeze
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

open CNNA.NullScreen CNNA.PaperELink
open CNNA.PaperEPrototype (ideal)
open CNNA.PaperEPilot (system gain)
local notation "dev" => CNNA.PaperESource.Machine
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "block" => CNNA.PaperETrain.tick
local notation "four" => s (s (s u))
variable {c : Site} (m : dev p c) (g : FFLateralSite) (K : F) (n b : TreeN)
local notation "both" => stations m g K r n b
local notation "sample" => sampleAt m g K r n b
local notation "gen" => raw m g K n b
local notation "live" => runLive m g K r n b

theorem duration_state (i : Bool) {t : TreeN} (ht : L t (reserve r n b)) :
    ticks (both t) i = t := by
  obtain ⟨l,hl⟩ := TreeN.exists_of_le ht
  rw [drive_live,hl,actual_receiver]
  exact depth_tape p r.g r.κ P r.K _ _

theorem actual_signed (i : Bool) (t a : TreeN)
    (ht : L (s (distance r i+t)+a) (reserve r n b)) :
    read p r.c i a (both (s (distance r i+t)+a)).wire = side (sample t) i := by
  obtain ⟨l,hl⟩ := TreeN.exists_of_le ht
  rw [drive_live,signed_output,hl]
  exact signed_live_slot r (out p b gen) i t a l

theorem flight_stamp (i : Bool) (t a : TreeN)
    (ht : L (s (distance r i+t)+a) (reserve r n b))
    (Λ : Lorentz) (z : V) {e : TreeN} (he : Echo r i e) :
    let b' := both (s (distance r i+t)+a)
    read p r.c i a b'.wire = side (sample t) i ∧
    backdate i Λ z e a b' = num (s t) := by
  refine ⟨actual_signed r m g K n b i t a ht,?_⟩
  rw [backdate,timeAt,samplePoint,CNNA.PaperESpace.frame,remove_origin,observer,
      duration_state r m g K n b i ht,measured r i he,← TreeN.add_succ,TreeN.add_assoc]
  change num (distance r i+(s t+a)) + -num (distance r i) + -num a = num (s t)
  rw [natR_add,add_right_comm (num (distance r i)),add_neg_cancel,zero_add,natR_add,
    add_assoc,add_neg_cancel,add_zero]

theorem padded_slot (xs : List (H p)) (δ a : TreeN) :
    slot p r.g a (xs ++ emptySlots r δ) = slot p r.g a xs := by
  induction xs generalizing a with
  | nil =>
    rw [List.nil_append,dark_slot]
    cases a <;> rfl
  | cons h xs ih =>
    cases a with
    | nil => rfl
    | cons h t => exact ih t

theorem stored_transfer {j : TreeN} {d : TreeN → TreeN} {δ : TreeN} {v : TreeN → Bench p}
    (hx : Tracks r j d δ v) (i : Bool) {t : TreeN} (ht : L t (variableBudget r.a r.b j d)) (a : TreeN) :
    slot p r.g a ((v (δ+t)).used i) = PaperERadar.record r j d i t a := by
  rw [(hx _ ht i).2.2,padded_slot]
  rfl

end CNNA.PaperELive
