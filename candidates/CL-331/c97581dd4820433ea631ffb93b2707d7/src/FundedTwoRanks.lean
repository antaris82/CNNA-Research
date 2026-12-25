import FundedIdentifiability

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.Radiative CNNA.Radiative.DonorReload
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
namespace CNNA.FundedStatistics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "debit" => CNNA.RadiativeStability.debit
variable (p : N) (c : Site) (b : TreeN)
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "O" => run p c b
local notation "I" => fresh p c.toPorts
local notation "q" => cl104Beta b
local notation "a" => cl104A b
set_option maxHeartbeats 300000

theorem original_first_fresh (d : F) :
    I (G (O (preStart p c b d) (s o))) = a*(𝟙+q*q) := by
    have he := prefix_fresh p c b (H (preStart p c b d)) (twoInput p c b d)
        (s (s o)) o (general_prelude_prefix p c b d) (TreeN.zero_lt_succ _)
    rw [run_zero,run_zero] at he
    rw [run_one,he,(first_cycle p c b d).2.2.2.2.2.2,
        ← mul_assoc,mul_comm q a,mul_assoc,left_distrib,mul_one,add_comm]

theorem original_first_threshold_both :
    Raw p c b (fullOn p c b) (s o) ∧ Raw p c b (fullOff p c b) (s o) := by
    unfold Raw fullOn fullOff
    rw [run_shift,fresh_shift,original_first_fresh,original_first_fresh]
    have ha := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
    have ht := TreeR.add_le_add_left (𝟙:F) (TreeR.le_of_lt (beta_interval b).1)
    rw [add_zero] at ht
    have hz := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ha) ht
    rw [mul_one] at hz
    have h := TreeR.lt_of_lt_of_le (alpha_margin b) (c109_sq_le_sq (TreeR.le_of_lt ha) hz)
    exact ⟨h,h⟩

theorem original_two_rank_paid :
    Funded p c b (fullOn p c b) (s o) ∧ Funded p c b (fullOn p c b) (s (s o)) ∧
    Funded p c b (fullOff p c b) (s o) ∧ ¬Funded p c b (fullOff p c b) (s (s o)) := by
    have h := full_two_debits p c b
    have ht := original_first_threshold_both p c b
    exact ⟨⟨ht.1,h.1⟩,(actual_second p c b).1,⟨ht.2,h.2.1⟩,(actual_second p c b).2.2⟩

theorem no_reduced_two_rank_law :
    ¬ ∃ f : F → F → (TreeN → F) → Prop,
        ∀ x, (Funded p c b x (s o) ∧ Funded p c b x (s (s o))) ↔
            f (E p x) (LoadedContact.pilot p c x) (LoadedContact.feed p c x) := by
    rintro ⟨f,h⟩
    have hx := original_two_rank_paid p c b
    have hh := (h (fullOn p c b)).mp ⟨hx.1,hx.2.1⟩
    have he : LoadedContact.feed p c (fullOn p c b) = LoadedContact.feed p c (fullOff p c b) :=
        funext (entire_same_feed p c b)
    rw [full_energy,full_pilot,he] at hh
    exact hx.2.2.2 ((h (fullOff p c b)).mpr hh).2

end CNNA.FundedStatistics
