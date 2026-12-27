import Phase3_0271.WindowGate
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperEWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i4" => s (s (s (s o)))
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Ready" => ffDRPPhaseReady
local notation "Armed" => ffDRPPhaseArmed
local notation "Record" => ffDRPPhaseRecord
local notation "Round" => ffDRPPhaseReleaseRound

def lampCut (g : FFLateralSite) := ffBufferRead g.node i4 ⟨s (s o),by decide +kernel⟩

/-- Ω norm weight projected on the existing record output arm. -/
def lamp (p : N) (g : FFLateralSite) (v : H p) : F :=
  E p (omegaHaarCompletion_reminimize p (lampCut g) v)

theorem lamp_ready (p : N) (g : FFLateralSite) : lamp p g (Ready p g) = 𝟘 := by
  have hr : omegaHaarCompletion_reminimize p (lampCut g) (Ready p g) =
      omegaHaarCompletion_zero p := (ff_drp_phase_release_initial_dark p g).1
  rw [lamp,hr,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]

theorem lamp_record (p : N) (g : FFLateralSite) (n : TreeN) :
    lamp p g (Record p g n) = 𝟙 := (ff_drp_phase_release_energy_read p g n).2.2.2

theorem ready_energy (p : N) (g : FFLateralSite) : E p (Ready p g) = 𝟙+𝟙 := by
  rw [← omegaHaarCompletion_pair_self,ready_norm]

theorem ready_record (p : N) (g : FFLateralSite) (n : TreeN) :
    B p (Ready p g) (Record p g n) = 𝟘 := by
  induction n with
  | nil =>
    change B p (Ready p g) (Record p g o) = 𝟘
    rw [omegaHaarCompletion_pair_comm,(ff_drp_phase_release_gram p g).2.2.2.2]
  | cons u n ih =>
    cases u
    cases n with
    | nil =>
      change B p (Ready p g) (Record p g (s o)) = 𝟘
      rw [← ff_drp_phase_release_round_armed,← ff_drp_phase_release_round_ready p g,
        ff_drp_phase_release_round_pair,omegaHaarCompletion_pair_comm,
        (ff_drp_phase_release_gram p g).2.2.2.1]
    | cons u n =>
      cases u
      change B p (Ready p g) (Record p g (s (s n))) = 𝟘
      rw [← ff_drp_phase_release_round_old,← ff_drp_phase_release_round_ready p g,
        ff_drp_phase_release_round_pair]
      exact ih

/-- One local contact followed by one protected shift. -/
def contact (p : N) (g : FFLateralSite) (k x : F) (v : H p) : H p :=
  Round p g (gate p g k x v)

theorem contact_pair (p : N) (g : FFLateralSite) (k x : F) (v w : H p) :
    B p (contact p g k x v) (contact p g k x w) = B p v w := by
  unfold contact
  rw [ff_drp_phase_release_round_pair,gate_pair]

theorem contact_ready (p : N) (g : FFLateralSite) (k x : F) (h : k*x ≤ 𝟘) :
    contact p g k x (Ready p g) = Ready p g := by
  rw [contact,gate_ready p g k x h,ff_drp_phase_release_round_ready]

theorem contact_fire (p : N) (g : FFLateralSite) (k x : F) (h : 𝟙 ≤ k*x) :
    contact p g k x (Ready p g) = Record p g (s o) := by
  rw [contact,gate_armed p g k x h,ff_drp_phase_release_round_armed]

theorem contact_old (p : N) (g : FFLateralSite) (k x : F) (n : TreeN) :
    contact p g k x (Record p g (s n)) = Record p g (s (s n)) := by
  rw [contact,gate_old,ff_drp_phase_release_round_old]

end CNNA.PaperEWindow
