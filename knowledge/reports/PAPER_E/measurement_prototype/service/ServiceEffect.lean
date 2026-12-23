import ServiceContrast
import BreachLive
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion
namespace CNNA.PaperEService
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "Ready" => ffDRPPhaseReady
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)

open CNNA.DotPositiveEffectLimit CNNA.DotHiddenEffectMixture
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "J" => c109Half
local notation "G" => (𝟙+𝟙:F)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

open ListOps CNNA.PaperEBreach CNNA.SixArm CNNA.PaperECapture
local notation "Sum" => SComplex.sumRL
local notation "q" => CNNA.PaperEPrototype.ideal

variable {v : H p} {L : H p → H p}

theorem dark_bound (hv : Live p g v) (h : Effect p L)
    (hz : B p (Ready p g) (L (Ready p g)) = 𝟘) :
    responseAt p L v ≤ lamp p g v := by
    obtain ⟨a,w,hw,e⟩ := as_split p g hv.1
    have hu := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (h.upper w)
    have hc := dark_cross p L h (Ready p g) w hz
    have hr : omegaHaarCompletion_reminimize p (lampCut g) (Ready p g) = omegaHaarCompletion_zero p := (ff_drp_phase_release_initial_dark p g).1
    have hw' : J * B p w w = lamp p g v := by
        rw [stored_pair p g hw hw,left_distrib,← right_distrib, c109_half_double,one_mul,e,lamp,
            omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hr,
            omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,lampPair,
            omegaHaarCompletion_pair_self]
    rw [hw'] at hu
    rw [responseAt,e,omegaHaarCompletion_add_comm,quad_expand p L h,hc,hz,mul_zero,
        mul_zero,add_zero,add_zero,add_zero,omegaHaarCompletion_add_comm,← e]
    exact hu

theorem reached_contrast {c : Site} {W : H p → H p} {z : TreeZ} {a : TreeN}
    (hc : Captures p c q (s (s TreeN.two)) W z false a) (r : TreeN)
    {I : Type} (l : List I) (w : I → F) (T : I → H p → H p)
    (h : ∀ i, InL i l → Effect p (T i)) (hw : ∀ i, InL i l → 𝟘 ≤ w i) (hn : Sum l w = 𝟙) :
    let X := snapshots p c g W z a r
    let u := slot p g o (X (s (clock a)))
    let f := fun y => J * Sum l (fun i => w i*B p y (T i y))
    let δ := f u + -f (Ready p g)
    δ*δ ≤ lamp p g u ∧ lamp p g u < 𝟙 ∧
        lamp p g (slot p g TreeN.two (X (s (s (s (clock a)))))) = 𝟙 := by
    obtain ⟨_,hl,hv,he,_,hs⟩ := captured_live g hc r
    have hh := contrast p g hv (convex_effect p l w T h hw hn)
    dsimp only [responseAt] at hh
    rw [average_pair,average_pair] at hh
    refine ⟨hh,hl,?_⟩
    rw [hs]
    exact he

end CNNA.PaperEService
