import Phase3_0265.PreludeFunding

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative

namespace CNNA.SharedRecordCost

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
open CNNA.Radiative.DonorReload
variable (p : N) (c : Site) (b : TreeN)
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "Q" => SiblingCapture.recordCut c
local notation "U" => DonorReload.run p c b
local notation "H" => DonorReload.next p c b
local notation "G" => Radiative.step p c b
local notation "I" => fresh p c.toPorts
local notation "K" => DonorReload.previous p c b
local notation "X" => DonorReload.start p c b
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def read (x : V p) (n : TreeN) : F := I (G (U x n))

def cost (x : V p) (n : TreeN) : F := read p c b x n * read p c b x n

theorem cost_nonneg (x : V p) (n : TreeN) : 𝟘 ≤ cost p c b x n :=
    c109_mul_self_nonneg _

theorem read_protected (x : V p) (n j : TreeN) :
    B p (R (s j)) (P p Q (U x (s n+j))) = read p c b x n :=
    DonorReload.permanent p c b x n j

theorem read_direct (x : V p) (n j : TreeN) :
    B p (R (s j)) (U x (s n+j)) = read p c b x n := by
    have hh := read_protected p c b x n j
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,SiblingCapture.regional_mode] at hh
    exact hh

theorem two_mode_balance (v w x : V p) (hv : B p v v = 𝟙)
    (hw : B p w w = 𝟙) (ho : B p w v = 𝟘) :
    E p x = B p v x*B p v x + B p w x*B p w x +
        E p (strip p w (strip p v x)) := by
    rw [strip_ledger p v x hv,strip_ledger p w (strip p v x) hw,
        strip_pair p v w x ho,add_assoc]

theorem two_ages_balance (x : V p) (n m : TreeN) (hne : n ≠ m) :
    E p x = cost p c b x n + cost p c b x m +
        E p (strip p (R (s (s n))) (strip p (R (s (s m))) (U x (s n+s m)))) := by
    let y := U x (s n+s m)
    have hne' : s (s n) ≠ s (s m) := fun h =>
        hne (TreeN.succ_injective (TreeN.succ_injective h))
    have h := two_mode_balance p (R (s (s m))) (R (s (s n))) y
        (SiblingCapture.out_unit p c _) (SiblingCapture.out_unit p c _)
        (SiblingCapture.out_ne p c _ _ hne')
    have hn : B p (R (s (s m))) y = read p c b x n := read_direct p c b x n (s m)
    have hm : B p (R (s (s n))) y = read p c b x m := by
        unfold y
        rw [TreeN.add_comm (s n) (s m)]
        exact read_direct p c b x m (s n)
    rw [hn,hm,DonorReload.run_energy] at h
    exact h

theorem two_cost_budget (x : V p) (n m : TreeN) (hne : n ≠ m) :
    cost p c b x n+cost p c b x m ≤ E p x := by
    have hh := two_ages_balance p c b x n m hne
    have h := TreeR.add_le_add_left (cost p c b x n+cost p c b x m)
        (omegaHaarCompletion_energy_nonneg p (strip p (R (s (s n))) (strip p (R (s (s m))) (U x (s n+s m)))))
    rw [add_zero,← hh] at h
    exact h

theorem unique_majority (x : V p) (threshold : F) (hB : E p x < threshold+threshold)
    (n m : TreeN) (hne : n ≠ m) :
    ¬ (threshold ≤ cost p c b x n ∧ threshold ≤ cost p c b x m) := by
    intro h
    exact TreeR.not_lt_of_le (TreeR.le_trans (TreeR.add_le_add h.1 h.2)
        (two_cost_budget p c b x n m hne)) hB

theorem majority_persistent (x : V p) (threshold : F) (n : TreeN)
    (h : threshold ≤ cost p c b x n) (j : TreeN) :
    threshold ≤ B p (R (s j)) (P p Q (U x (s n+j))) *
        B p (R (s j)) (P p Q (U x (s n+j))) := by
    rw [read_protected, cost] at *
    exact h

theorem funded_first_read : 𝟘 < read p c b X (s o) := by
    have h := (inlet_two_records p c b o).1
    rw [read_protected] at h
    unfold read at h ⊢
    rw [run_zero] at h
    rw [run_one]
    exact h

theorem funded_second_read : read p c b X (s (s o)) < 𝟘 := by
    have h := (inlet_two_records p c b o).2
    rw [read_protected] at h
    unfold read at h ⊢
    rw [run_one] at h
    rw [run_succ,run_one]
    exact h

theorem funded_two_costs : 𝟘 < cost p c b X (s o) ∧
    𝟘 < cost p c b X (s (s o)) := by
    constructor
    · exact TreeR.mul_pos (funded_first_read p c b) (funded_first_read p c b)
    · have h := funded_second_read p c b
      have hn : 𝟘 < -(read p c b X (s (s o))) := by
        rw [TreeR.lt_def] at h ⊢
        rw [zero_add] at h
        rw [neg_zero,add_zero]
        exact h
      have hp := TreeR.mul_pos hn hn
      rw [neg_mul_neg] at hp
      exact hp

theorem funded_two_budget : cost p c b X (s o)+cost p c b X (s (s o)) ≤
    cl104Beta b*cl104Beta b+𝟙+𝟙+cl104Beta b*cl104Beta b+𝟙 := by
    rw [← start_energy p c b]
    exact two_cost_budget p c b X _ _ (by decide +kernel)

theorem silent_cost (r v : F) (n : TreeN) :
    cost p c b (silentLoaded p c r v) n = 𝟘 := by
    have h := read_protected p c b (silentLoaded p c r v) n o
    rw [silent_protected_blank,omegaHaarCompletion_pair_zero_right] at h
    unfold cost
    rw [← h,zero_mul]

theorem silent_preparation_energy (r v : F) :
    E p (silentLoaded p c r v) = r*r+v*v+r*r := by
    have h : prepared p c r r v 𝟘 𝟘 = silentLoaded p c r v := by
        unfold prepared Radiative.arrived silentLoaded
        simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    rw [← h,prepared_energy]
    simp only [zero_mul,add_zero]

theorem silent_positive_no_majority :
    let x := silentLoaded p c 𝟙 𝟙
    let t : F := 𝟙+𝟙
    𝟘 < E p x ∧ E p x < t+t ∧ ∀ n : TreeN, ¬ t ≤ cost p c b x n := by
    dsimp only
    rw [silent_preparation_energy]
    simp only [one_mul]
    have h1 := TreeR.add_lt_add_right (𝟙 : F) (show (𝟘 : F) < 𝟙 from TreeR.zero_lt_one)
    rw [zero_add] at h1
    have h2 := TreeR.add_lt_add_right (𝟙 : F) h1
    have h3 := TreeR.add_lt_add_right (𝟙+𝟙+𝟙 : F) (show (𝟘 : F) < 𝟙 from TreeR.zero_lt_one)
    rw [zero_add,add_comm 𝟙 (𝟙+𝟙+𝟙 : F),add_assoc (𝟙+𝟙 : F)] at h3
    refine ⟨TreeR.lt_trans (TreeR.lt_trans TreeR.zero_lt_one h1) h2,h3,?_⟩
    intro n h
    rw [silent_cost] at h
    exact TreeR.not_lt_of_le h (TreeR.lt_trans TreeR.zero_lt_one h1)

set_option maxHeartbeats 900000 in
theorem funded_reversal :
    P p Q X = Z p ∧ 𝟘 < B p (R (s o)) (P p Q (H (H X))) ∧
        K (K (H (H X))) = X ∧ P p Q (K (K (H (H X)))) = Z p := by
    have h := (inlet_two_records p c b o).1
    rw [TreeN.add_zero,run_one] at h
    have e : K (K (H (H X))) = X := by
        rw [(DonorReload.inverse p c b (H X)).1,(DonorReload.inverse p c b X).1]
    refine ⟨start_blank p c b,h,e,?_⟩
    rw [e]
    exact start_blank p c b

end CNNA.SharedRecordCost
