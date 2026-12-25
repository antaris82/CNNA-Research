import FundedOriginalRanks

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
local notation "P" => omegaHaarCompletion_reminimize
local notation "debit" => CNNA.RadiativeStability.debit
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "O" => run p c b
local notation "I" => fresh p c.toPorts
local notation "q" => cl104Beta b
local notation "a" => cl104A b
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem original_second_fresh (d : F) :
    I (G (O (preStart p c b d) (s (s o)))) = I (G (H (twoInput p c b d))) := by
    have he := prefix_fresh p c b (H (preStart p c b d)) (twoInput p c b d)
        (s (s o)) (s o) (general_prelude_prefix p c b d) (TreeN.lt_succ_self _)
    rw [run_one,run_one] at he
    rw [run_succ,run_one]
    exact he

theorem original_threshold_both :
    commonThreshold b < I (G (O (fullOn p c b) (s (s o))))*I (G (O (fullOn p c b) (s (s o)))) ∧
    commonThreshold b < I (G (O (fullOff p c b) (s (s o))))*I (G (O (fullOff p c b) (s (s o)))) := by
    unfold fullOn fullOff
    rw [run_shift,fresh_shift,original_second_fresh,original_second_fresh]
    have hh := second_write_both p c b
    unfold on off at hh
    rw [next_shift,fresh_shift] at hh
    exact hh

def Raw (x : V p) (n : TreeN) : Prop :=
    commonThreshold b < I (G (O x n))*I (G (O x n))

def Funded (x : V p) (n : TreeN) : Prop := Raw p c b x n ∧ 𝟘 < debit p c (O x n)

theorem actual_second :
    Funded p c b (fullOn p c b) (s (s o)) ∧
        Raw p c b (fullOff p c b) (s (s o)) ∧ ¬Funded p c b (fullOff p c b) (s (s o)) := by
    have h := full_two_debits p c b
    have hr := original_threshold_both p c b
    exact ⟨⟨hr.1,h.2.2.1⟩,hr.2,fun hh => TreeR.lt_irrefl _ (TreeR.lt_trans hh.2 h.2.2.2)⟩

theorem regional_both (j : TreeN) :
    commonThreshold b < E p (P p (SiblingCapture.recordCut c) (O (fullOn p c b) (s (s (s o))+j))) ∧
    commonThreshold b < E p (P p (SiblingCapture.recordCut c) (O (fullOff p c b) (s (s (s o))+j))) :=
    ⟨TreeR.lt_of_lt_of_le (original_threshold_both p c b).1 (regional_energy_lower p c b _ (s (s o)) j),
     TreeR.lt_of_lt_of_le (original_threshold_both p c b).2 (regional_energy_lower p c b _ (s (s o)) j)⟩

theorem no_reduced_funded_decoder :
    ¬ ∃ f : F → F → (TreeN → F) → Prop,
        ∀ x, Funded p c b x (s (s o)) ↔ f (E p x) (LoadedContact.pilot p c x) (LoadedContact.feed p c x) := by
    rintro ⟨f,h⟩
    have hh := (h (fullOn p c b)).mp (actual_second p c b).1
    have he : LoadedContact.feed p c (fullOn p c b) = LoadedContact.feed p c (fullOff p c b) :=
        funext (entire_same_feed p c b)
    rw [full_energy,full_pilot,he] at hh
    exact (actual_second p c b).2.2 ((h (fullOff p c b)).mpr hh)

end CNNA.FundedStatistics
