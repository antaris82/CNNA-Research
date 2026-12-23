import Unit15DInput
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
local notation "iter" => CNNA.PaperERegeneration.orbit

def actual (t : F) (age : TreeN) : H p :=
  let n := s (s (distance r i)) + age
  slot p r.g age ((observe r (feed i t) (n+o) n).used i)

def energy (t : F) (age : TreeN) := lamp p r.g (actual r i t age)

theorem low {y : F} (hk : 𝟘 ≤ r.K) (hy : y ≤ P) :
    contact p r.g r.K (y + -P) (Ready p r.g) = Ready p r.g := by
  apply contact_ready
  have h := TreeR.add_le_add_right (-P) hy
  rw [add_neg_cancel] at h
  have m := TreeR.mul_le_mul_of_nonneg_left hk h
  rwa [mul_zero] at m

theorem prefix_dark (hk : 𝟘 ≤ r.K) (t : F) :
    tapeOf p r.g r.κ P r.K (counted r (feed i t) i) (s (distance r i)) =
       emptySlots r (s (distance r i)) := by
  have he := warmup r hk (feed i t) o (fun v hv => False.elim (TreeN.not_lt_zero v hv)) i
    (t:=distance r i) (by rw [TreeN.add_zero]; exact TreeN.le_refl _)
  let rows := tapeOf p r.g r.κ P r.K (counted r (feed i t) i) (distance r i)
  change PaperEActivation.fresh p r.g P r.K (counted r (feed i t) i (s (distance r i))) rows :: recoat p r.g r.κ rows = _
  dsimp only [rows]
  rw [he,first_bank,PaperEActivation.fresh,empty_fixed,
     empty_mass,zero_add,one_mul,low r hk bounded]
  rfl

theorem second_slot (hk : 𝟘 ≤ r.K) (t : F) (age : TreeN) :
    actual r i t age =
      iter p r.g r.κ (contact p r.g r.K (balance t + -P) (Ready p r.g)) age := by
  unfold actual
  dsimp only
  rw [actual_receiver]
  change slot p r.g age (tapeOf p r.g r.κ P r.K (counted r (feed i t) i)
      (s (s (distance r i)) + age)) = _
  rw [PaperERegeneration.retained,PaperERegeneration.seed,second_bank,prefix_dark r i hk,
    PaperEActivation.fresh,empty_mass,zero_add,one_mul]

theorem dark (hk : 𝟘 ≤ r.K) {t : F} (ht : balance t ≤ P) (age : TreeN) :
    energy r i t age = 𝟘 := by
  rw [energy,second_slot r i hk,low r hk ht]
  have hf : iter p r.g r.κ (Ready p r.g) age = Ready p r.g := by
    induction age with
    | nil => rfl
    | cons h n ih =>
      rw [PaperERegeneration.orbit,ih,renew_dark]
  rw [hf,lamp_ready]

theorem both_dark (hk : 𝟘 ≤ r.K) (age : TreeN) :
    energy r i 𝟘 age = 𝟘 ∧ energy r i J age = 𝟘 :=
  ⟨dark r i hk (by rw [no_second]; exact bounded) age,dark r i hk half_bound age⟩

theorem bright (hk : 𝟘 ≤ r.K) (age : TreeN) :
    actual r i 𝟙 age =
      iter p r.g r.κ (contact p r.g r.K (P*J) (Ready p r.g)) age := by
  rw [second_slot r i hk,full_second,add_right_comm,add_neg_cancel,zero_add]

theorem at_contact (hk : 𝟘 < r.K) :
    energy r i 𝟙 o = DotActiveDetector.fraction (r.K*(P*J)) ∧ 𝟘 < energy r i 𝟙 o := by
  rw [energy,bright r i (TreeR.le_of_lt hk)]
  change lamp p r.g (contact p r.g r.K (P*J) (Ready p r.g)) = _ ∧ 𝟘 < lamp p r.g (contact p r.g r.K (P*J) (Ready p r.g))
  rw [DotActiveDetector.lamp_fresh]
  exact ⟨rfl, discharge (TreeR.mul_pos hk (TreeR.mul_pos price_pos c109_half_pos))⟩

theorem immediate (hk : 𝟘 ≤ r.K) (hg : T ≤ r.K*P) (age : TreeN) :
    energy r i 𝟙 age = 𝟙 := by
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hg
  rw [left_distrib,mul_one,c109_half_double,mul_comm J, mul_assoc] at h
  rw [energy,bright r i hk,contact_fire _ _ _ _ h,wait_lit,lamp_record]

theorem eventually (hk : 𝟘 < r.K) (hκ : 𝟙 < r.κ) :
    ∃ n : TreeN, ∀ b : TreeN, energy r i 𝟙 (n+b) = 𝟙 := by
  have h := (at_contact r i hk).2
  rw [energy,bright r i (TreeR.le_of_lt hk)] at h
  obtain ⟨n,hn⟩ := PaperERegeneration.finished p r.g hκ
    (live_contact p r.g r.K (P*J) (ready_live p r.g)) h
  refine ⟨n,fun b => ?_⟩
  rw [energy,bright r i (TreeR.le_of_lt hk)]
  exact (hn b).2.1
end CNNA.PaperEUnit.Detector
