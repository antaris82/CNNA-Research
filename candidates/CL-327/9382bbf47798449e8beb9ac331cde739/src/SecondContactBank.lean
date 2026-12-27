import Phase3_0265.PreludeFunding

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.DonorReload

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize

variable (p : OmegaNode o) (c : Site) (b : TreeN)

local notation "A" => mode p c.g.first c.l o
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "H" => next p c b
local notation "U" => run p c b
local notation "k" => bank p c.toPorts
local notation "i" => slot p c.toPorts
local notation "u" => LoadedContact.pilot p c
local notation "q" => cl104Beta b
local notation "X" => twoInput p c b q
local notation "X₀" => start p c b

set_option maxHeartbeats 320000
set_option maxRecDepth 4096

theorem second_inlet_contact_coordinates :
    let x := H (H X₀)
    let y := Radiative.contact p c x
    u x*i x = -𝟙 ∧ k x = -(q*(q*q)) ∧ B p A y = -(q*(q*q)) ∧ k y = -q := by
    obtain ⟨hReady, hPilot, hFeed⟩ := prelude_prefix p c b
    have beforeSecond := TreeN.lt_succ_self (s o)
    have hCore := prefix_core p c b (H X₀) X (s o)
        ⟨hReady, hPilot, fun j hj => hFeed j (TreeN.lt_trans hj beforeSecond)⟩
    rw [run_one, run_one] at hCore
    have hControl : u (H (H X₀))*i (H (H X₀)) = -𝟙 := by
        rw [← run_one p c b (H X₀), run_pilot, run_arrival, hPilot, hFeed (s o) beforeSecond,
            ← run_arrival, ← run_pilot p c b X (s o), run_one]
        exact second_match p c b q
    have hBank := hCore.1.2.1.trans (bank_after_first p c b q)
    obtain ⟨hReserveNext, hBankNext⟩ := contact_minus p c (H (H X₀)) hControl
    exact ⟨hControl, hBank, hReserveNext.trans hBank,
        hBankNext.trans (congrArg (fun r : F => -r) (two_inlet_ready p c b).1)⟩

theorem second_inlet_funded_residual (j : TreeN) :
    let x := H (H X₀)
    let y := Radiative.contact p c x
    B p A y ≠ 𝟘 ∧
        𝟘 < B p A x*B p A x + -(B p A y*B p A y) ∧
        B p (R (s j)) (P p (SiblingCapture.recordCut c) (U (H X₀) (s (s o)+j))) < 𝟘 := by
    have hq := cl104_beta_ne_zero b
    refine ⟨?_, second_inlet_debit p c b, (inlet_two_records p c b j).2⟩
    intro hZero
    have hNeg := (second_inlet_contact_coordinates p c b).2.2.1.symm.trans hZero
    have hZeroCube := congrArg (fun r : F => -r) hNeg
    rw [neg_neg, neg_zero] at hZeroCube
    exact hq (TreeR.eq_zero_of_mul_eq_zero_of_ne hq
        (TreeR.eq_zero_of_mul_eq_zero_of_ne hq hZeroCube))

end CNNA.Radiative.DonorReload
