import Unit15Product
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Cascade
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

local notation "Roll" => ffDRPPhaseReleaseRound
local notation "Ar" => ffDRPPhaseArmed
local notation "T" => (𝟙+𝟙:F)

def reverseRound (x : H p) :=
  ffDRPPhaseReleaseGate p g (L p (I g).first true (L p (I g).second true x))

theorem reverse_roll (x : H p) : reverseRound p g (Roll p g x) = x := by
  unfold reverseRound ffDRPPhaseReleaseRound ffPairedLateralStep
  have h (a : FFLateralSite) (y : H p) : L p a true (L p a false y) = y :=
    ff_lateral_limit_inverse p a false y
  rw [h,h,twice_release]

theorem roll_reverse (x : H p) : Roll p g (reverseRound p g x) = x := by
  unfold reverseRound ffDRPPhaseReleaseRound ffPairedLateralStep
  have h (a : FFLateralSite) (y : H p) : L p a false (L p a true y) = y :=
    ff_lateral_limit_inverse p a true y
  rw [twice_release,h,h]

def pulse (x : H p) := contact p g 𝟙 𝟙 (reverseRound p g x)

theorem pulse_pair (x y : H p) : B p (pulse p g x) (pulse p g y) = B p x y := by
  rw [pulse,pulse,contact_pair,← ff_drp_phase_release_round_pair p g,roll_reverse,roll_reverse]

theorem pulse_inverse (x : H p) : pulse p g (pulse p g x) = x := by
  have h (z : H p) : gate p g 𝟙 𝟙 (gate p g 𝟙 𝟙 z) = z :=
    ff_outlet_rank_involutive p _ _ _ (normal_norm p g _)
  unfold pulse contact
  rw [reverse_roll,h,roll_reverse]

theorem pulse_sum (x y : H p) : pulse p g (A p x y) = A p (pulse p g x) (pulse p g y) := by
  have h : reverseRound p g (A p x y) = A p (reverseRound p g x) (reverseRound p g y) := by
    conv => rhs; rw [← reverse_roll p g (A p _ _),round_add,roll_reverse,roll_reverse]
  unfold pulse
  rw [h,contact_add]

theorem pulse_scale (a : F) (x : H p) : pulse p g (S p a x) = S p a (pulse p g x) := by
  have h : reverseRound p g (S p a x) = S p a (reverseRound p g x) := by
    conv => rhs; rw [← reverse_roll p g (S p _ _),round_scale,roll_reverse]
  unfold pulse
  rw [h,contact_scale]

theorem pulse_fires : pulse p g (R p g) = Q p g u := by
  have h : reverseRound p g (R p g) = R p g := by
    have e := reverse_roll p g (R p g)
    rwa [ff_drp_phase_release_round_ready] at e
  rw [pulse,h]
  exact contact_fire p g 𝟙 𝟙 (by rw [mul_one]; exact TreeR.le_refl _)

theorem pulse_resets : pulse p g (Q p g u) = R p g := by
  rw [← pulse_fires,pulse_inverse]

def localCell (a b : F) := A p (S p a (R p g)) (S p b (Q p g u))

theorem slot_flip (a b : F) : pulse p g (localCell p g a b) = localCell p g b a := by
  rw [localCell,pulse_sum,pulse_scale,pulse_scale,pulse_fires,pulse_resets,
      omegaHaarCompletion_add_comm,localCell]

theorem slot_lamp (a b : F) : lamp p g (localCell p g a b) = b*b := by
  have hr : omegaHaarCompletion_reminimize p (lampCut g) (R p g) =
      omegaHaarCompletion_zero p := (ff_drp_phase_release_initial_dark p g).1
  have hq := lamp_record p g u
  unfold lamp at hq
  rw [lamp,localCell,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hr,
     omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,
     omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_energy_scale,hq,mul_one]

end CNNA.PaperEUnit.Cascade
