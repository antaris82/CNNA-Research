import Phase3_0265.TwoInletPreparation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.DonorReload

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "W" => ffLateralIn p c.g.second
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "U" => run p c b
local notation "I" => fresh p c.toPorts
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "q" => cl104Beta b
local notation "X" => twoInput p c b q
local notation "X₀" => start p c b
set_option maxHeartbeats 320000

theorem start_energy : E p X₀ = q*q+𝟙+𝟙+q*q+𝟙 := by
    let z := prepared p c q q 𝟙 𝟘 𝟙
    have hz : B p (W (s o)) z = 𝟘 := (prepared_reads p c q q 𝟙 𝟘 𝟙).2.2.2.2.2.2.2 o
    have hh := prepared_energy p c q q 𝟙 𝟘 𝟙
    change E p z = _ at hh
    rw [← omegaHaarCompletion_pair_self] at hh ⊢
    unfold start
    change B p (omegaHaarCompletion_add p z (omegaHaarCompletion_scale p (-𝟙) (W (s o))))
        (omegaHaarCompletion_add p z (omegaHaarCompletion_scale p (-𝟙) (W (s o)))) = _
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hz,
        (omegaHaarCompletion_pair_comm p z (W (s o))).trans hz,cl104_gWW,mul_zero,add_zero,zero_add]
    rw [hh]
    simp only [zero_mul,add_zero,mul_one,neg_mul_neg]
    let x := PE.var o
    exact polyCheck_sound (lookup [q]) (show polyCheck
        (x*x+PE.one+x*x+PE.one+PE.one) (x*x+PE.one+PE.one+x*x+PE.one) = true from by decide +kernel)

theorem start_blank : P p (SiblingCapture.recordCut c) X₀ = Z p := by
    unfold start
    have h : P p (SiblingCapture.recordCut c) (W (s o)) = Z p := SiblingCapture.source_region_dark p c c.g.secondIn (s o)
    rw [omegaHaarCompletion_reminimize_add,blank_region,omegaHaarCompletion_reminimize_scale,h,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem first_inlet_debit :
    𝟘 < B p A (H X₀)*B p A (H X₀) + -(B p A (Radiative.contact p c (H X₀))*B p A (Radiative.contact p c (H X₀))) := by
    obtain ⟨hc,hp,hf⟩ := prelude_prefix p c b
    have h := prefix_debit p c b (H X₀) X o ⟨hc,hp,fun j hj => hf j (TreeN.lt_trans hj (TreeN.lt_succ_self _))⟩
    rw [run_zero,run_zero] at h
    rw [h]
    exact first_debit_positive p c b

theorem second_inlet_debit :
    𝟘 < B p A (H (H X₀))*B p A (H (H X₀)) + -(B p A (Radiative.contact p c (H (H X₀)))*B p A (Radiative.contact p c (H (H X₀)))) := by
    have h := prefix_debit p c b (H X₀) X (s o) (prelude_prefix p c b)
    rw [run_one,run_one] at h
    rw [h]
    exact second_debit_positive p c b

theorem inlet_two_records (j : TreeN) :
    𝟘 < B p (R (s j)) (P p (SiblingCapture.recordCut c) (U (H X₀) (s o+j))) ∧
        B p (R (s j)) (P p (SiblingCapture.recordCut c) (U (H X₀) (s (s o)+j))) < 𝟘 := by
    rw [first_inlet_record,second_inlet_record]
    exact ⟨first_fresh_positive p c b,second_fresh_negative p c b⟩

theorem two_inlet_ready : B p A (H (H X₀)) = q ∧ B p M (H (H X₀)) = 𝟘 := by
    obtain ⟨hc,hp,hf⟩ := prelude_prefix p c b
    have he := prefix_core p c b (H X₀) X (s o) ⟨hc,hp,fun j hj => hf j (TreeN.lt_trans hj (TreeN.lt_succ_self _))⟩
    rw [run_one,run_one] at he
    exact ⟨he.1.1.trans (first_cycle p c b q).1,he.2.trans (first_cycle p c b q).2.1⟩

theorem two_inlet_energy (n : TreeN) : E p (U X₀ n) = q*q+𝟙+𝟙+q*q+𝟙 := by
    rw [run_energy,start_energy]

theorem two_inlet_cost : slot p c.toPorts (H X₀)*slot p c.toPorts (H X₀) = 𝟙 ∧
    slot p c.toPorts (H (H X₀))*slot p c.toPorts (H (H X₀)) = 𝟙 := by
    obtain ⟨hc,hp,hf⟩ := prelude_prefix p c b
    have h₀ := hf o (TreeN.zero_lt_succ _)
    have h₁ := hf (s o) (TreeN.lt_succ_self _)
    change slot p c.toPorts (H X₀) = slot p c.toPorts X at h₀
    change B p (W o) (H X₀) = B p (W o) X at h₁
    have h₂ : slot p c.toPorts (H (H X₀)) = slot p c.toPorts (H X) := by rw [next_slot,next_slot,h₁]
    rw [h₀,h₂]
    exact ⟨(equal_trigger_cost p c b).1,(equal_trigger_cost p c b).2.1⟩

theorem silent_protected_blank (r v : F) (n : TreeN) : P p (SiblingCapture.recordCut c) (U (silentLoaded p c r v) n) = Z p := by
    rw [silent_run]
    unfold silentLoaded
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        SiblingCapture.source_region_dark p c c.l (s (s (s o))),omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero]
    exact SiblingCapture.silent_region_dark p c b r v o

end CNNA.Radiative.DonorReload
