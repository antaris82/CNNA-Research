import RegrowthBench
import Clicks

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation
namespace CNNA.PaperERegeneration
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_energy
local notation "Ready" => ffDRPPhaseReady
local notation "C" => r173RotationCoord
local notation "L" => TreeN.PathLE
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperEFront CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap
open CNNA.PaperESpace CNNA.PaperECapture CNNA.PaperETrain
local notation "U" => r173RotationOne

open CNNA.PaperEPrototype CNNA.PaperFOutletLimit
variable {p : N} {c : Site} {g : FFLateralSite} {W : H p → H p}
  {q : C} {κ K : F} {a n l k : TreeN} {z : TreeZ} {i : Bool} {Y : TreeN → F}

theorem same_startup (hk : 𝟘 ≤ K) (hy : Y = integrate p q n i a) (g : FFLateralSite)
    (κ : F) (t : TreeN) (ht : L t a) : same p g κ price K Y t := by
    induction t with
    | nil => exact ⟨rfl,trivial⟩
    | cons d t ih =>
        cases d
        have h := ih (TreeN.le_trans (TreeN.le_succ t) ht)
        refine ⟨?_,(startup hk hy g (s t) ht).1⟩
        change seed p g κ price K Y t :: recoat p g κ (tape p g κ price K Y t) =
          output p g price K Y t :: shift p g (walk p g price K Y t)
        rw [same_seed h,h.1,recoat_settled p g κ h.2]

theorem same_boundary (hs : Spaced q K n) (hy : Y = integrate p q (s n) i a)
    (g : FFLateralSite) (κ : F) (hk : L k (s n)) :
    same p g κ price K Y (tick k+a) := by
    induction k with
    | nil => exact same_startup hs.1 hy g κ a (TreeN.le_refl _)
    | cons d k ih =>
        cases d
        have h := TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hk)
        have h₀ := ih (TreeN.le_trans h (TreeN.le_succ n))
        obtain ⟨e₁,e₂,e₃,e₄⟩ := exact_block hs hy g h
        have h₁ := same_next h₀ (Or.inl e₁)
        have h₂ := same_next h₁ (Or.inl e₂)
        change same p g κ price K Y (tick (s k)+a)
        rw [tick_step,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add]
        exact same_symbol (same_symbol h₂ e₃) e₄

def view (p : N) (c : Site) (g : FFLateralSite) (W : H p → H p) (κ K : F) (x : H p)
    (l : TreeN) (i : Bool) (t : TreeN) :=
    face p g (travel (machine p c g W κ K) (start p g x l) (s t)) i

theorem view_seed (x : H p) {t : TreeN} (h : L (s t) l) :
    view p c g W κ K x l i t = seed p g κ price K (drive p c W x i) t := by
    obtain ⟨r,hr⟩ := TreeN.exists_of_le h
    rw [view,hr,realized]
    rfl

theorem same_pattern (hs : Spaced q K n) (hc : Captures p c q (s n) W z i a)
    (g : FFLateralSite) (κ : F) (hk : L k n) (hl : L (tick (s k)+a) l) :
    Pattern p g (view p c g W κ K (launchAt p c q (s n) z) l i) i a k := by
    let x := launchAt p c q (s n) z
    have hd : drive p c W x i = integrate p q (s n) i a := funext (current_bank hc)
    have h₀ := same_boundary hs hd g κ (TreeN.le_trans hk (TreeN.le_succ n))
    obtain ⟨e₁,e₂,e₃,e₄⟩ := exact_block hs hd g hk
    have h₁ := same_next h₀ (Or.inl e₁)
    have h₂ := same_next h₁ (Or.inl e₂)
    have h₃ := same_symbol h₂ e₃
    let t := tick k + a
    rw [tick_step,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add] at hl
    have u₃ := TreeN.le_trans (TreeN.le_succ (s (s (s t)))) hl
    have u₂ := TreeN.le_trans (TreeN.le_succ (s (s t))) u₃
    have u₁ := TreeN.le_trans (TreeN.le_succ (s t)) u₂
    exact ⟨(view_seed x u₁).trans ((same_seed h₀).trans e₁),
        (view_seed x u₂).trans ((same_seed h₁).trans e₂),
        (view_seed x u₃).trans ((same_seed h₂).trans e₃),
        (view_seed x hl).trans ((same_seed h₃).trans e₄)⟩

end CNNA.PaperERegeneration
