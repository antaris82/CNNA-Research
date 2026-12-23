import BreachTrain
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


variable {p : N} {c : Site} {W T R : H p → H p} {z : TreeZ} {a : TreeN} (g : FFLateralSite)

theorem captured_live (hc : Captures p c q b W z false a) (r : TreeN) :
    let X := snapshots p c g W z a r
    let t := clock a
    let v := slot p g o (X (s t))
    𝟘 < lamp p g v ∧ lamp p g v < 𝟙 ∧ Live p g v ∧
        lamp p g (orbit p g D v TreeN.two) = 𝟙 ∧
        Stored p g (orbit p g D v TreeN.two) ∧
        slot p g TreeN.two (X (s (s (s t)))) = orbit p g D v TreeN.two := by
    let t := clock a
    let X := snapshots p c g W z a r
    have hc₀ : linked p g (X (s t)) := by
        have h : s (s (s (clock a))) + r = s t + s (s r) := by
            simp only [t,TreeN.succ_add,TreeN.add_succ]
        unfold X snapshots
        dsimp only
        rw [h,realized]
        exact tape_live p g D P K _ _
    obtain ⟨_,_,_,hs,_⟩ := captured g hc r
    obtain ⟨v,w,_,he,_,h₀,h₁,_,_,_,_,_,_,_,_,_,_,_,hr,_,_,hst,hfull,_⟩ := hs
    have hₑ : X (s t) = v :: X t := he
    have hᵣ : X (s (s (s t))) =
        Ready p g :: renew p g D w :: renew p g D (renew p g D v) :: X t := hr
    rw [hₑ] at hc₀
    have h₀' : slot p g o (X (s t)) = v := by rw [hₑ];rfl
    have h₁' : slot p g TreeN.two (X (s (s (s t)))) = orbit p g D v TreeN.two := by
        rw [hᵣ];rfl
    let v₀ := slot p g o (X (s t))
    change 𝟘 < lamp p g v₀ ∧ lamp p g v₀ < 𝟙 ∧ Live p g v₀ ∧
        lamp p g (orbit p g D v₀ TreeN.two) = 𝟙 ∧
        Stored p g (orbit p g D v₀ TreeN.two) ∧
        slot p g TreeN.two (X (s (s (s t)))) = orbit p g D v₀ TreeN.two
    unfold v₀
    rw [h₀']
    exact ⟨h₀,h₁,hc₀.1,hfull,hst,h₁'⟩

theorem native_witness (p : N) (c : Site) (x d : TreeN) :
    let l := x+d
    ∃ T R : H p → H p, Native p c U U T R ∧
        let V := recordStep p c T (Z l) (-Z l)
        (∀ v w, omegaHaarCompletion_pair p (V v) (V w) = omegaHaarCompletion_pair p v w) ∧
        (∀ r : TreeN, Witness p c g V 𝟘 l r ∧ Witness p c g V (-Z d) x r) := by
    obtain ⟨T,R,h,he,_⟩ := common_capture_exists p c (Z (x+d)) (-Z (x+d))
    exact ⟨T,R,h,he,captured_settings g h x d⟩
end CNNA.PaperEBreach
