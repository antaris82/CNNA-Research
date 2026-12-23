import DotServiceFirst
import Phase3_0172.GenesisBilateralBuffer
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService
namespace CNNA.DotServicePort
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => r181ResponseEval
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm

variable (p v : N) (b : TreeN) (c d : Child (r248Arity b)) (l : TreeN)

def selectedPort : Bool → H p → H p
  | false => id
  | true => E p (ffBufferStep p v b c d l)

def incoming := ffBufferMode p v b (ffBufferWord b d o)
def outgoing := ffBufferMode p v b (ffBufferWord b c o)

theorem hold_input : selectedPort p v b c d l false (incoming p v b d) = incoming p v b d := rfl

theorem release_input (hc : c ≠ d) :
    selectedPort p v b c d l true (incoming p v b d) = outgoing p v b c :=
    ff_buffer_admit p v b c d hc l

theorem branch_pair (hc : c ≠ d) (flag : Bool) (x y : H p) :
    B p (selectedPort p v b c d l flag x) (selectedPort p v b c d l flag y) = B p x y := by
    cases flag with
    | false => rfl
    | true => exact ff_buffer_step_pair_preserved p v b c d hc l x y

theorem held_and_released_orthogonal (hc : c ≠ d) :
    B p (selectedPort p v b c d l false (incoming p v b d))
        (selectedPort p v b c d l true (incoming p v b d)) = 𝟘 := by
    rw [hold_input,release_input p v b c d l hc,incoming,outgoing]
    exact ff_buffer_arms_orthogonal p v b d c (Ne.symm hc) o o

def currentPermission (k h : Quad) : Bool := @decide _ (decideGEOne (product k h))

theorem current_permission_iff (g : FFLateralSite) (k h : Quad) {x : H p}
    (he : eval h = lamp p g x) :
    currentPermission k h = true ↔ 𝟙 ≤ eval k * lamp p g x := by
    letI := decideGEOne (product k h)
    rw [currentPermission,decide_eq_true_iff,product_eval,he]

theorem current_release (g : FFLateralSite) (hc : c ≠ d) (k h : Quad) {x : H p}
    (hv : Live p g x) (he : eval h = lamp p g x) (hs : currentPermission k h = true) :
    Stored p g (renew p g (eval k) x) ∧
    selectedPort p v b c d l (currentPermission k h) (incoming p v b d) = outgoing p v b c := by
    have hκ := (current_permission_iff p g k h he).mp hs
    exact ⟨(saturated p g hv hκ).1,by rw [hs,release_input p v b c d l hc]⟩

theorem current_hold (g : FFLateralSite) (k h : Quad) {x : H p}
    (he : eval h = lamp p g x) (hs : currentPermission k h = false) :
    ¬ 𝟙 ≤ eval k * lamp p g x ∧
    selectedPort p v b c d l (currentPermission k h) (incoming p v b d) = incoming p v b d := by
    refine ⟨fun hκ => ?_,by rw [hs,hold_input]⟩
    have ht := (current_permission_iff p g k h he).mpr hκ
    rw [hs] at ht
    contradiction

end CNNA.DotServicePort
