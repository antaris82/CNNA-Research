import BreachRest
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperERegeneration CNNA.PaperECompletion CNNA.PaperEExact.Four
namespace CNNA.PaperEBreach.Other
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "D" => (𝟙+𝟙:F)
local notation "K" => (CNNA.PaperEExact.kappa CNNA.PaperEExact.two)
local notation "Ready" => ffDRPPhaseReady
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperETracking CNNA.PaperEAlgorithm CNNA.PaperEEmpty
local notation "k" => (s TreeN.two)
local notation "b" => (s k)
local notation "U" => r173RotationOne
local notation "Z" => TreeZ.ofN
local notation "q" => CNNA.PaperEPrototype.ideal
open CNNA.PaperEExact.Four.B
local notation "u" => TreeN.one
local notation "j" => TreeN.two
local notation "num" => (TreeR.natR : TreeN → F)
variable {p : N} {c : Site} {W T R : H p → H p} {z : TreeZ} {a : TreeN} (g : FFLateralSite)

private theorem paid {x y : F} (h : x < y) : P*x ≤ P*y :=
    TreeR.le_of_lt (TreeR.mul_lt_mul_of_pos_left price_pos h)

theorem second (hc : Captures p c q b W z true a) :
    let Y := received p c W b z true
    let l := s (s (clock a))
    Complete p g (A p g Y l) j ∧ Complete p g (A p g Y (s l)) j ∧
        D < acc true q b ∧ acc true q b < D+𝟙 := by
    let Y := received p c W b z true
    let t := s (s (s (tick u))) + a
    have hm : ∀ i, Y i ≤ Y (s i) := fun i => ((drive_window hc).2 i).1
    have e0 : Y t = P * earlyInput q true u := by
        unfold Y t
        rw [← received_eval hc,wave_delay]
        exact pulse_eval true u
    have e1 : Y (s t) = P * acc true q j := by
        unfold Y t
        simp only [← TreeN.succ_add]
        rw [← received_eval hc,wave_delay]
        exact base_eval true j
    have e2 : Y (s (s t)) = P * acc true q j := by
        unfold Y t
        simp only [← TreeN.succ_add]
        rw [← received_eval hc,wave_delay]
        exact base_eval true j
    have e4 : Y (s (s (s (s t)))) = P * earlyInput q true j := by
        unfold Y t
        simp only [← TreeN.succ_add]
        rw [← received_eval hc,wave_delay]
        exact pulse_eval true j
    have e5 : Y (s (s (s (s (s t))))) = P * acc true q k := by
        unfold Y t
        simp only [← TreeN.succ_add]
        rw [← received_eval hc,wave_delay]
        exact base_eval true k
    have e6 : Y (s (s (s (s (s (s t)))))) = P * acc true q k := by
        unfold Y t
        simp only [← TreeN.succ_add]
        rw [← received_eval hc,wave_delay]
        exact base_eval true k
    have e7 : Y (s (s (s (s (s (s (s t))))))) = P * acc true q k := by
        unfold Y t
        simp only [← TreeN.succ_add]
        rw [← received_eval hc,wave_delay]
        exact base_eval true k
    have e9 : Y (s (s (s (s (s (s (s (s (s t))))))))) = P * acc true q b := by
        unfold Y t
        simp only [← TreeN.succ_add]
        rw [← received_eval hc,wave_delay]
        exact base_eval true b
    have e10 : Y (s (s (s (s (s (s (s (s (s (s t)))))))))) = P * acc true q b := by
        unfold Y t
        simp only [← TreeN.succ_add]
        rw [← received_eval hc,wave_delay]
        exact base_eval true b
    have h₀ : Complete p g (A p g Y t) o := by
        apply clean p g
        apply silent p g hm
        rw [e0]
        have h := paid before₁
        rw [mul_one] at h
        exact h
    have h₂ := once p g h₀ e1 (z := cp) (by rw [TreeR.natR_zero,zero_add];rfl)
        first_range.1 first_range.2 (e2.trans e1.symm)
    have h₄ : Y (s (s (s (s t)))) ≤ P*(num u+𝟙) := by
        rw [e4,TreeR.natR_one]
        exact paid before₂
    have h₃ := stay p g h₂ (TreeR.le_trans (hm _) h₄)
    have hh := stay p g h₃ h₄
    have hcq : cq < 𝟙 := by
        apply clear d_pos
        rw [mul_one]
        exact TreeR.lt_trans second_range.2 d_gt
    have h₇ := twice p g hh e5 (z := cq) (by change cq = D*(acc true q k + -(num u+𝟙));rw [TreeR.natR_one];rfl)
        second_range.1 hcq second_light (e6.trans e5.symm) (e7.trans e6.symm)
    have hn : num j = D := by
        change num (s u) = _
        rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one]
    have h₉ : Y (s (s (s (s (s (s (s (s (s t))))))))) ≤ P*(num j+𝟙) := by
        rw [e9,hn]
        exact paid final_bound
    have h₈ := stay p g h₇ (TreeR.le_trans (hm _) h₉)
    have hs := stay p g h₈ h₉
    have he := stay p g hs (by rw [e10]; rw [show num (s (s o)) = D from hn];exact paid final_bound)
    have heq : s (s (clock a)) = s (s (s (s (s (s (s (s (s t)))))))) := by
        simp only [t,clock,TreeN.succ_add]
        rfl
    have h₅ : D < acc true q k := by
        have h : 𝟘 < acc true q k + -D := by apply clear d_pos;rw [mul_zero];exact second_range.1
        have hh₀ := TreeR.add_lt_add_right D h
        rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hh₀
    have hv := TreeR.le_trans (hm (s (s (s (s (s t)))))) (TreeR.le_trans (hm _)
        (TreeR.le_trans (hm _) (hm _)))
    rw [e5,e9] at hv
    have hb : D < acc true q b := clear price_pos
        (TreeR.lt_of_lt_of_le (TreeR.mul_lt_mul_of_pos_left price_pos h₅) hv)
    dsimp only
    rw [heq]
    exact ⟨hs,he,hb,final_bound⟩
end CNNA.PaperEBreach.Other
