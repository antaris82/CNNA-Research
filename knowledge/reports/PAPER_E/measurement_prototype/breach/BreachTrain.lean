import BreachCount
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperERegeneration CNNA.PaperECompletion CNNA.PaperEExact.Four
namespace CNNA.PaperEBreach
set_option maxHeartbeats 240000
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

def clock (a : TreeN) := s (s (tick k))+a

variable {p : N} {c : Site} {W T R : H p → H p} {z : TreeZ} {a : TreeN} (g : FFLateralSite)

theorem doses (hc : Captures p c q b W z false a) :
    let Y := received p c W b z false
    let t := clock a
    Y t = P * acc false q k ∧ Y (s t) = P*eWeight ∧
        Y (s (s t)) = P*lWeight ∧ Y (s (s (s t))) = P*lWeight := by
    dsimp only [clock]
    constructor
    · rw [← received_eval hc,wave_delay]
      exact base_eval false k
    constructor
    · rw [← TreeN.succ_add,← received_eval hc,wave_delay]
      exact pulse_eval false k
    constructor
    · rw [← TreeN.succ_add,← TreeN.succ_add,← received_eval hc,wave_delay]
      exact base_eval false b
    · rw [← TreeN.succ_add,← TreeN.succ_add,← TreeN.succ_add,← received_eval hc,wave_delay]
      exact base_eval false b

def snapshots (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (z : TreeZ) (a r t : TreeN) :=
    let total := s (s (s (clock a))) + r
    let x := start p g (launchAt p c q b z) total
    (travel (machine p c g W D K) x t).used false

def Witness (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (z : TreeZ) (a r : TreeN) : Prop :=
    let Y := received p c W b z false
    let t := clock a
    let X := snapshots p c g W z a r
    Y (s t) = P*eWeight ∧ Y (s (s t)) = P*lWeight ∧ Y (s (s (s t))) = Y (s (s t)) ∧
        Stages p g (X t) (X (s t)) (X (s (s t))) (X (s (s (s t)))) ∧
        Breach p g (X (s t)) (X (s (s t))) (X (s (s (s t))))

theorem captured (hc : Captures p c q b W z false a) (r : TreeN) :
    Witness p c g W z a r := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := doses hc
    let Y := received p c W b z false
    let t := clock a
    have hm : ∀ i, Y i ≤ Y (s i) := fun i => ((drive_window hc).2 i).1
    have hp : Y t ≤ P := by
        have h := TreeR.mul_lt_mul_of_pos_left price_pos prior_bound
        rw [mul_one] at h
        unfold Y t
        rw [h₀]
        exact TreeR.le_of_lt h
    have h := stages p g hm t hp h₁ h₂ h₃
    let X := snapshots p c g W z a r
    have eh : Stages p g (X t) (X (s t)) (X (s (s t))) (X (s (s (s t)))) := by
        have er (j d : TreeN) (he : s (s (s t)) + r = j+d) : X j = tape p g D P K Y j := by
            unfold X snapshots
            dsimp only
            rw [show s (s (s (clock a))) + r = j+d from he,realized]
            rfl
        rw [er t (s (s (s r))) (by simp only [TreeN.succ_add,TreeN.add_succ]),
            er (s t) (s (s r)) (by simp only [TreeN.succ_add,TreeN.add_succ]),
            er (s (s t)) (s r) (by simp only [TreeN.succ_add,TreeN.add_succ]),
            er (s (s (s t))) r rfl]
        exact h
    exact ⟨h₁,h₂,h₃.trans h₂.symm,eh,count_stages p g eh⟩

theorem captured_settings (hh : Native p c U U T R) (x d r : TreeN) :
    let l := x+d
    let V := recordStep p c T (Z l) (-Z l)
    Witness p c g V 𝟘 l r ∧ Witness p c g V (-Z d) x r := by
    obtain ⟨ha,_,hb,_⟩ := capture_switch hh q b x d
    exact ⟨captured g ha r,captured g hb r⟩
end CNNA.PaperEBreach
