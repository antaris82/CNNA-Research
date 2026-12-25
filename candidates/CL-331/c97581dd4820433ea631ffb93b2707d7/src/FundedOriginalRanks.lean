import FundedPrelude

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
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
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "debit" => CNNA.RadiativeStability.debit
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "U" => L (s (s (s (s o))))
local notation "W" => ffLateralIn p c.g.second
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "G" => Radiative.step p c b
local notation "C" => Radiative.contact p c
local notation "H" => next p c b
local notation "O" => run p c b
local notation "I" => fresh p c.toPorts
local notation "q" => cl104Beta b
local notation "X" => twoInput p c b
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def fullOn : V p := preStart p c b q
def fullOff : V p := shifted p c q (preStart p c b 𝟘)

theorem preStart_energy (d : F) : E p (preStart p c b d) = d*d+q*q+𝟙+𝟙+𝟙 := by
    let z := prepared p c d q 𝟙 𝟘 𝟙
    have hz : B p (W (s o)) z = 𝟘 := (prepared_reads p c d q 𝟙 𝟘 𝟙).2.2.2.2.2.2.2 o
    have hh := prepared_energy p c d q 𝟙 𝟘 𝟙
    change E p z = _ at hh
    rw [← omegaHaarCompletion_pair_self] at hh ⊢
    unfold preStart
    change B p (A p z (S p (-𝟙) (W (s o)))) (A p z (S p (-𝟙) (W (s o)))) = _
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hz,
        (omegaHaarCompletion_pair_comm p z (W (s o))).trans hz,cl104_gWW,mul_zero,add_zero,zero_add]
    rw [hh]
    simp only [zero_mul,zero_add,mul_one,neg_mul_neg,add_assoc,add_comm,add_left_comm]

theorem preStart_dark (d : F) : B p U (preStart p c b d) = 𝟘 := by
    rw [preStart_read,prepared_spectator_dark,
        (omegaHaarCompletion_pair_comm p U (W (s o))).trans (spectator_w p c _),mul_zero,add_zero]

theorem full_energy : E p (fullOn p c b) = E p (fullOff p c b) := by
    unfold fullOn fullOff
    rw [shift_energy p c _ _ (preStart_dark p c b 𝟘),preStart_energy,preStart_energy,zero_mul,zero_add]
    simp only [add_comm,add_left_comm]

theorem preStart_feed (d : F) (j : TreeN) :
    LoadedContact.feed p c (preStart p c b d) j =
        if j = s o then 𝟙 else if j = s (s o) then -𝟙 else 𝟘 := by
    obtain ⟨_,_,_,hi,_,_,hw,ht⟩ := preStart_reads p c b d
    cases j with
    | nil =>
        change slot p c.toPorts (preStart p c b d) = 𝟘
        exact hi
    | cons h j =>
        cases h
        cases j with
        | nil => exact hw
        | cons h j =>
            cases h
            cases j with
            | nil => exact ht
            | cons h j =>
                cases h
                change B p (W (s (s j))) (preStart p c b d) = _
                rw [preStart_read,(prepared_reads p c d q 𝟙 𝟘 𝟙).2.2.2.2.2.2.2 (s j),
                    cl104_gWWne p c.g.second _ _ (fun he => by cases TreeN.succ_injective he),
                    mul_zero,add_zero]
                rfl

theorem entire_same_feed (j : TreeN) :
    LoadedContact.feed p c (fullOn p c b) j = LoadedContact.feed p c (fullOff p c b) j := by
    unfold fullOn fullOff
    rw [same_feed,preStart_feed,preStart_feed]

theorem full_pilot : LoadedContact.pilot p c (fullOn p c b) = LoadedContact.pilot p c (fullOff p c b) := by
    unfold fullOn fullOff LoadedContact.pilot
    rw [probe_unchanged p c q _ _ (spectator_left p c _ (by decide +kernel))]
    exact (preStart_reads p c b q).2.2.1.trans (preStart_reads p c b 𝟘).2.2.1.symm

theorem preStart_blank (d : F) : P p (SiblingCapture.recordCut c) (preStart p c b d) = Z p := by
    unfold preStart
    have h : P p (SiblingCapture.recordCut c) (W (s o)) = Z p :=
        SiblingCapture.source_region_dark p c c.g.secondIn (s o)
    rw [omegaHaarCompletion_reminimize_add,blank_region,omegaHaarCompletion_reminimize_scale,h,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem both_blank : P p (SiblingCapture.recordCut c) (fullOn p c b) = Z p ∧
    P p (SiblingCapture.recordCut c) (fullOff p c b) = Z p := by
    refine ⟨preStart_blank p c b q,?_⟩
    unfold fullOff shifted
    rw [omegaHaarCompletion_reminimize_add,preStart_blank,omegaHaarCompletion_reminimize_scale,
        SiblingCapture.source_region_dark p c c.l (s (s (s (s o)))),
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem full_rank_debit (d : F) (j : TreeN) (hj : TreeN.PathLT j (s (s o))) :
    debit p c (O (H (preStart p c b d)) j) = debit p c (O (X d) j) := by
    obtain ⟨he,hp,hf⟩ := general_prelude_prefix p c b d
    exact prefix_debit p c b _ _ j ⟨he,hp,fun k hk => hf k (TreeN.lt_of_lt_of_le hk (TreeN.succ_le_of_lt hj))⟩

theorem full_two_debits :
    𝟘 < debit p c (O (fullOn p c b) (s o)) ∧
    𝟘 < debit p c (O (fullOff p c b) (s o)) ∧
    𝟘 < debit p c (O (fullOn p c b) (s (s o))) ∧
    debit p c (O (fullOff p c b) (s (s o))) < 𝟘 := by
    unfold fullOn fullOff
    rw [run_shift,run_shift,debit_shift,debit_shift]
    have h0 (d : F) := full_rank_debit p c b d o (TreeN.zero_lt_succ _)
    have h1 (d : F) := full_rank_debit p c b d (s o) (TreeN.lt_succ_self _)
    have hh0 (d : F) : debit p c (H (preStart p c b d)) = debit p c (X d) := h0 d
    have hh1 (d : F) : debit p c (H (H (preStart p c b d))) = debit p c (H (X d)) := h1 d
    rw [run_one,run_one,run_succ,run_one,run_succ,run_one,hh0,hh0,hh1,hh1]
    exact ⟨(both_first_funded p c b).1,by rw [debit_first]; exact (beta_interval b).1,
        second_debit_positive p c b,zero_donor_debit_negative p c b⟩

theorem full_second_record (d : F) (j : TreeN) :
    B p (R (s j)) (P p (SiblingCapture.recordCut c) (O (H (preStart p c b d)) (s (s o)+j))) =
        I (G (H (X d))) := by
    rw [prefix_record p c b _ _ (s (s o)) (s o) j (general_prelude_prefix p c b d)
        (TreeN.lt_succ_self _),DonorReload.permanent,run_one]

end CNNA.FundedStatistics
