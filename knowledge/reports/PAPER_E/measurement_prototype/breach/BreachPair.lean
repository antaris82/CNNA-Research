import BreachSecond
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
open CNNA.PaperEBreach.Other
local notation "j" => TreeN.two

def endpoint (a : TreeN) := s (s (clock a))

def joint (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (z : TreeZ) (a f r t : TreeN) :=
    let total := s (endpoint a) + (s (endpoint f) + r)
    let x := start p g (launchAt p c q b z) total
    travel (machine p c g W D K) x t

def Outcome (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p)
    (z : TreeZ) (a f r : TreeN) : Prop :=
    let X := joint p c g W z a f r
    let a₀ := (X (endpoint a)).used false
    let a₁ := (X (s (endpoint a))).used false
    let b₀ := (X (endpoint f)).used true
    let b₁ := (X (s (endpoint f))).used true
    𝟙 < acc false q b ∧ acc false q b < D ∧ D < acc true q b ∧ acc true q b < D+𝟙 ∧
        Tally p g a₀ j o ∧ Tally p g b₀ j j ∧ Tally p g a₁ j j ∧ Tally p g b₁ j j ∧
        FullSlots p g a₁ j ∧ FullSlots p g b₀ j ∧ FullSlots p g b₁ j ∧
        Breach p g ((X (s (clock a))).used false) a₀ a₁

variable {p : N} {c : Site} {W T R : H p → H p} {z : TreeZ} {a f : TreeN} (g : FFLateralSite)

theorem both (ha : Captures p c q b W z false a) (hb : Captures p c q b W z true f)
    (r : TreeN) : Outcome p c g W z a f r := by
    let X := joint p c g W z a f r
    obtain ⟨_,_,_,_,h⟩ := captured g ha (s (endpoint f)+r)
    obtain ⟨h₀,h₁,hf,hg⟩ := second g hb
    have e₀ : Complete p g ((X (endpoint f)).used true) j := by
        have h' : s (endpoint a) + (s (endpoint f) + r) = endpoint f + s (s (endpoint a) + r) := by
            rw [TreeN.add_left_comm,TreeN.succ_add,TreeN.add_succ]
        unfold X joint
        dsimp only
        rw [h',realized]
        exact h₀
    have e₁ : Complete p g ((X (s (endpoint f))).used true) j := by
        have h' : s (endpoint a) + (s (endpoint f) + r) = s (endpoint f) + (s (endpoint a) + r) :=
            TreeN.add_left_comm _ _ _
        unfold X joint
        dsimp only
        rw [h',realized]
        exact h₁
    have z₀ := complete_facts p g e₀
    have z₁ := complete_facts p g e₁
    exact ⟨late_cell.1,late_cell.2,hf,hg,h.2.1,z₀.2.1,h.2.2.1,z₁.2.1,
        h.2.2.2.2.2.2.2.2.2.2,z₀.2.2.1,z₁.2.2.1,h⟩

theorem pair_settings (hh : Native p c U U T R) (x d r : TreeN) :
    let l := x+d
    let V := recordStep p c T (Z l) (-Z l)
    Outcome p c g V 𝟘 l l r ∧ Outcome p c g V (-Z d) x (l+d) r := by
    obtain ⟨ha,hb,hc,hd⟩ := capture_switch hh q b x d
    exact ⟨both g ha hb r,both g hc hd r⟩

theorem native_pair_witness (p : N) (c : Site) (x d : TreeN) :
    let l := x+d
    ∃ T R : H p → H p, Native p c U U T R ∧
        let V := recordStep p c T (Z l) (-Z l)
        (∀ v w, omegaHaarCompletion_pair p (V v) (V w) = omegaHaarCompletion_pair p v w) ∧
        (∀ r : TreeN, Outcome p c g V 𝟘 l l r ∧ Outcome p c g V (-Z d) x (l+d) r) := by
    obtain ⟨T,R,h,he,_⟩ := common_capture_exists p c (Z (x+d)) (-Z (x+d))
    exact ⟨T,R,h,he,pair_settings g h x d⟩
end CNNA.PaperEBreach
