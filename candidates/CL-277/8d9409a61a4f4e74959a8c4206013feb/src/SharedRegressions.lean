import SharedCost

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.SharedRecordCost

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
variable (p : N) (c : Site) (b : TreeN)
local notation "H" => DonorReload.next p c b
local notation "U" => DonorReload.run p c b
local notation "G" => Radiative.step p c b
local notation "I" => fresh p c.toPorts
local notation "X" => DonorReload.start p c b
local notation "Y" => DonorReload.twoInput p c b (cl104Beta b)
local notation "A" => mode p c.g.first c.l o
local notation "Q" => DonorReload.threshold p c b
set_option maxHeartbeats 450000

theorem first_read_exact : read p c b X (s o) = I (G Y) := by
    have h := first_inlet_record p c b o
    rw [read_protected] at h
    unfold read at h ⊢
    rw [run_zero] at h
    rw [run_one]
    exact h

theorem second_read_exact : read p c b X (s (s o)) = I (G (H Y)) := by
    have h := second_inlet_record p c b o
    rw [read_protected] at h
    unfold read at h ⊢
    rw [run_one] at h
    rw [run_succ,run_one]
    exact h

theorem threshold_both : 𝟘 < Q ∧ Q < cost p c b X (s o) ∧ Q < cost p c b X (s (s o)) := by
    unfold cost
    rw [first_read_exact,second_read_exact]
    exact ⟨threshold_positive p c b,threshold_first p c b,
        TreeR.lt_trans (threshold_first p c b) (second_square_larger p c b)⟩

theorem threshold_not_majority : Q+Q ≤ E p X := by
    obtain ⟨_,h₁,h₂⟩ := threshold_both p c b
    exact TreeR.le_trans (TreeR.add_le_add (TreeR.le_of_lt h₁) (TreeR.le_of_lt h₂))
        (two_cost_budget p c b X _ _ (by decide +kernel))

def reserveDebit (x : V p) (n : TreeN) : F :=
    B p A (U x n)*B p A (U x n) +
        -(B p A (Radiative.contact p c (U x n))*B p A (Radiative.contact p c (U x n)))

theorem funded_debits : 𝟘 < reserveDebit p c b X (s o) ∧
    𝟘 < reserveDebit p c b X (s (s o)) := by
    unfold reserveDebit
    rw [run_succ p c b X (s o),run_one]
    exact ⟨first_inlet_debit p c b,second_inlet_debit p c b⟩

theorem zero_donor_positive_cost_negative_debit :
    let x := twoInput p c b 𝟘
    𝟘 < cost p c b x (s o) ∧ reserveDebit p c b x (s o) < 𝟘 := by
    dsimp only
    have h : read p c b (twoInput p c b 𝟘) (s o) < 𝟘 := by
        unfold read
        rw [run_one]
        exact zero_donor_still_emits p c b
    have hn : 𝟘 < -(read p c b (twoInput p c b 𝟘) (s o)) := by
        rw [TreeR.lt_def] at h ⊢
        rw [zero_add] at h
        rw [neg_zero,add_zero]
        exact h
    have hp := TreeR.mul_pos hn hn
    rw [neg_mul_neg] at hp
    refine ⟨hp,?_⟩
    unfold reserveDebit
    rw [run_one]
    exact zero_donor_debit_negative p c b

end CNNA.SharedRecordCost
