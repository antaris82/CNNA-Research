import Phase3_0265.PreparationBudget
import Phase3_0266.Res17Hamilton
import Phase3_0250.CL160ArmVacuum
import Phase3_0196.GenesisDRPWordDistance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.RadiativeEnergy
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "Gph" => ClockGeometry.graphEnergy
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "a" => L o
local notation "j₃" => s (s (s o))
local notation "m" => L j₃
local notation "u" => LoadedContact.pilot p c
local notation "i" => slot p c.toPorts
local notation "G" => DonorReload.next p c b
local notation "H" => DonorReload.previous p c b
local notation "arm" => ReserveHamilton.arm c
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem mode_energy (j : TreeN) : E p (L j) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self,LoadedContact.same]

private theorem unit_read_equal (x y : V p) (hx : E p x = 𝟙) (hy : E p y = 𝟙)
    (h : B p y x = 𝟙) : x = y := by
    have hh : E p (D p x y) = 𝟘 := by
        rw [ff_wd_difference_energy,hx,hy,omegaHaarCompletion_pair_comm p x y,h,add_neg_cancel]
    apply (omegaHaarCompletion_difference_zero_iff p x y).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_zero_pinned]
    exact (omegaHaarCompletion_energy_zero_iff p _).mp hh

theorem silent_contact (j : TreeN) : Radiative.contact p c (L j) = L j := by
    unfold Radiative.contact LoadedContact.control
    rw [show i (L j) = 𝟘 from LoadedContact.slot_orth p c j,mul_zero,
        CNNA.ContactTreeN.turn_zero,r174AmbientRotation_one]

theorem donor_to_reserve : G m = a := by
    apply unit_read_equal p _ _ ((next_energy p c b m).trans (mode_energy p c j₃)) (mode_energy p c o)
    rw [next_reserve,LoadedContact.same]

theorem reserve_to_donor : G a = m := by
    apply unit_read_equal p _ _ ((next_energy p c b a).trans (mode_energy p c o)) (mode_energy p c j₃)
    rw [next_donor,silent_contact,LoadedContact.same]

theorem reversed_exchange : H a = m ∧ H m = a := by
    constructor
    · rw [← donor_to_reserve p c b]
      exact (inverse p c b m).1
    · rw [← reserve_to_donor p c b]
      exact (inverse p c b a).1

theorem equal_donor_weight (Q : V p → F) (h : ∀ x, Q (G x) = Q x) : Q a = Q m := by
    have he := h a
    rw [reserve_to_donor] at he
    exact he.symm

theorem graph_weights : Gph p arm a = 𝟙 ∧ Gph p arm m = 𝟘 := by
    constructor
    · exact ClockGeometry.graph_first p arm
    · exact ClockGeometry.graph_deep p arm j₃ (by decide +kernel)

theorem graph_forward_backward :
    Gph p arm (G a) = 𝟘 ∧ Gph p arm (H a) = 𝟘 ∧ Gph p arm a = 𝟙 := by
    rw [reserve_to_donor,(reversed_exchange p c b).1]
    exact ⟨(graph_weights p c).2,(graph_weights p c).2,(graph_weights p c).1⟩

theorem graph_not_conserved : ¬ (∀ x, Gph p arm (G x) = Gph p arm x) := by
    intro h
    have he := equal_donor_weight p c b (Gph p arm) h
    rw [(graph_weights p c).1,(graph_weights p c).2] at he
    exact TreeR.zero_ne_one he.symm

def windowEnergy (r : F) (n : TreeN) (x : V p) : F :=
    B p x (ffO6SymmetricEnergy p arm (ffO6TaperWeight r n) n x)

theorem window_mode (r : F) (hr : 𝟘 ≤ r) (n j : TreeN) (hj : TreeN.PathLE j n) :
    windowEnergy p c r n (L j) = ffO6TaperLevel r n j := by
    unfold windowEnergy
    change B p (ffLateralOut p arm j)
        (ffO6SymmetricEnergy p arm (ffO6TaperWeight r n) n (ffLateralOut p arm j)) = _
    rw [ff_o6_taper_energy_level p arm r hr n j hj,omegaHaarCompletion_pair_scale_right,
        ff_o6_lateral_unit,mul_one]

theorem window_incompatible (r : F) (hr : 𝟘 < r) (n : TreeN) (hn : TreeN.PathLT j₃ n) :
    windowEnergy p c r n a < windowEnergy p c r n (G a) := by
    rw [reserve_to_donor,window_mode p c r (TreeR.le_of_lt hr) n o (TreeN.zero_le n),
        window_mode p c r (TreeR.le_of_lt hr) n j₃ (TreeN.le_of_lt hn)]
    change ffO6TaperGain r n o < ffO6TaperLevel r n j₃
    rw [ff_o6_taper_gain_first r n (TreeN.lt_of_le_of_lt (TreeN.zero_le j₃) hn)]
    exact ff_o6_vac_window_interior r hr n j₃ (TreeN.zero_lt_succ _) hn

theorem limiting_weights_incompatible (Q : V p → F) (r : F) (hr : 𝟘 < r)
    (h : ∀ x, Q (G x) = Q x)
    (h0 : Q a = ffO6ArmLevel r o) (h3 : Q m = ffO6ArmLevel r j₃) : False := by
    have he := equal_donor_weight p c b Q h
    rw [h0,h3,ff_o6_vac_arm_zero] at he
    exact TreeR.lt_irrefl _ (he.symm ▸ ff_o6_vac_arm_strict_above r hr (s (s o)))

theorem excess_weights_incompatible (Q : V p → F) (r : F) (hr : 𝟘 < r)
    (h : ∀ x, Q (G x) = Q x)
    (h0 : Q a = ffO6ArmLevel r o + -r) (h3 : Q m = ffO6ArmLevel r j₃ + -r) : False := by
    have he := equal_donor_weight p c b Q h
    rw [h0,h3] at he
    have he' := CRing.add_right_cancel he
    rw [ff_o6_vac_arm_zero] at he'
    exact TreeR.lt_irrefl _ (he'.symm ▸ ff_o6_vac_arm_strict_above r hr (s (s o)))

def pilotEnergy (w : F) (x : V p) : F := E p x + w*(u x*u x)

theorem pilot_conserved (w : F) (x : V p) : pilotEnergy p c w (G x) = pilotEnergy p c w x := by
    rw [pilotEnergy,pilotEnergy,next_energy,next_pilot]

theorem pilot_reverse (w : F) (x : V p) : pilotEnergy p c w (H x) = pilotEnergy p c w x := by
    have he := pilot_conserved p c b w (H x)
    rw [(inverse p c b x).2] at he
    exact he.symm

theorem pilot_nonneg (w : F) (hw : 𝟘 ≤ w) (x : V p) : 𝟘 ≤ pilotEnergy p c w x := by
    unfold pilotEnergy
    exact c109_add_nonneg (omegaHaarCompletion_energy_nonneg p x)
        (r84C_mul_nonneg hw (omegaReal_square_nonneg _))

end CNNA.RadiativeEnergy
