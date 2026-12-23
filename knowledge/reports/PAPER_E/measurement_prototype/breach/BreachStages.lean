import BreachCells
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
variable (p : N) (g : FFLateralSite)

def Stages (before early late rest : List (H p)) : Prop :=
    ∃ v w : H p, Dark p g before ∧
        early = v :: before ∧ lamp p g v = eLamp ∧ 𝟘 < lamp p g v ∧ lamp p g v < 𝟙 ∧
        𝟙 < eWeight ∧ eWeight < D ∧ 𝟙 < lWeight ∧ lWeight < D ∧
        D + -lWeight < 𝟙 + -mass p g early ∧
        late = w :: renew p g D v :: before ∧ lamp p g w = yield lControl ∧
        𝟘 < lamp p g w ∧ lamp p g w < 𝟙 ∧
        𝟘 < lamp p g (renew p g D v) ∧ lamp p g (renew p g D v) < 𝟙 ∧
        rest = Ready p g :: renew p g D w :: renew p g D (renew p g D v) :: before ∧
        Stored p g (renew p g D w) ∧ lamp p g (renew p g D w) = 𝟙 ∧
        Stored p g (renew p g D (renew p g D v)) ∧ lamp p g (renew p g D (renew p g D v)) = 𝟙 ∧
        mass p g rest = D ∧ FullSlots p g rest TreeN.two

private theorem blanks (xs : List (H p)) : FullSlots p g xs o := by
    induction xs with
    | nil => exact .none
    | cons _ _ ih => exact .skip ih

private theorem surplus {x y : F} (a : 𝟙 < D*x) (b : 𝟙 < D*y) : 𝟙 < x + y := by
    have h₀ := TreeR.add_lt_add_right (𝟙:F) a
    have h₁ := TreeR.add_lt_add_right (D*x) b
    rw [add_comm,add_comm (D*y)] at h₁
    apply clear d_pos
    rw [mul_one,left_distrib]
    exact TreeR.lt_trans h₀ h₁

theorem stages {Y : TreeN → F} (hm : ∀ t, Y t ≤ Y (s t)) (t : TreeN)
    (h₀ : Y t ≤ P) (h₁ : Y (s t) = P*eWeight)
    (h₂ : Y (s (s t)) = P*lWeight) (h₃ : Y (s (s (s t))) = P*lWeight) :
    let a := tape p g D P K Y
    Stages p g (a t) (a (s t)) (a (s (s t))) (a (s (s (s t)))) := by
    let a := tape p g D P K Y
    let v := seed p g D P K Y t
    let w := seed p g D P K Y (s t)
    have h := silent p g hm t h₀
    have eq₁ : a (s t) = v :: a t := by
        change v :: recoat p g D (a t) = _
        rw [dark_recoat p g h]
    have eq₂ : a (s (s t)) = w :: renew p g D v :: a t := by
        change w :: recoat p g D (a (s t)) = _
        rw [eq₁]
        change w :: renew p g D v :: recoat p g D (a t) = _
        rw [dark_recoat p g h]
    have hv : lamp p g v = eLamp := by
        change lamp p g (fresh p g P K (Y (s t)) (a t)) = _
        rw [h₁,lamp_first,dark_mass p g h,zero_add]
        rfl
    have he : mass p g (a (s t)) = eLamp := by
        rw [eq₁,mass,hv,dark_mass p g h,add_zero]
    have hw : lamp p g w = yield lControl := by
        change lamp p g (fresh p g P K (Y (s (s t))) (a (s t))) = _
        rw [h₂,lamp_first,he]
        rfl
    have hv₀ := seed_live p g D P K Y t
    have hw₀ := seed_live p g D P K Y (s t)
    have hr := early_renew p g hv₀ hv
    have hu : 𝟙 < D * lamp p g w := by rw [hw];exact late_lit.2.2
    have hv₁ := saturated p g (live_contact p g D (lamp p g v) hv₀) (TreeR.le_of_lt hr.2)
    have hw₁ := saturated p g hw₀ (TreeR.le_of_lt hu)
    have hr₀ : 𝟘 < lamp p g (renew p g D v) :=
        TreeR.lt_of_lt_of_le (by rw [hv]; exact early_lit.1) (renew_mono p g D hv₀)
    have hmass : 𝟙 < mass p g (a (s (s t))) := by
        rw [eq₂,mass,mass,dark_mass p g h,add_zero]
        exact surplus hu hr.2
    have le : Y (s (s (s t))) ≤ (mass p g (a (s (s t))) + 𝟙)*P := by
        have hle := TreeR.lt_trans late_cell.2 (TreeR.add_lt_add_right (𝟙:F) hmass)
        rw [h₃,mul_comm _ P]
        exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) (TreeR.le_of_lt hle)
    have eq₃ : a (s (s (s t))) =
        Ready p g :: renew p g D w :: renew p g D (renew p g D v) :: a t := by
        change fresh p g P K (Y (s (s (s t)))) (a (s (s t))) :: recoat p g D (a (s (s t))) = _
        rw [unlit p g le,eq₂]
        change Ready p g :: renew p g D w :: renew p g D (renew p g D v) :: recoat p g D (a t) = _
        rw [dark_recoat p g h]
    refine ⟨v,w,h,eq₁,hv,?_,?_,early_cell.1,early_cell.2,late_cell.1,late_cell.2,
        ?_,eq₂,hw,?_,?_,hr₀,hr.1,eq₃,hw₁.1,hw₁.2,hv₁.1,hv₁.2,?_,?_⟩
    · rw [hv]; exact early_lit.1
    · rw [hv]; exact early_lit.2
    · rw [he]; exact fails
    · rw [hw]; exact late_lit.1
    · rw [hw]; exact late_lit.2.1
    · have hww : lamp p g (renew p g D w) = 𝟙 := hw₁.2
      have hvv : lamp p g (renew p g D (renew p g D v)) = 𝟙 := hv₁.2
      change mass p g (a (s (s (s t)))) = D
      rw [eq₃,mass,mass,mass,lamp_ready,hww,hvv,dark_mass p g h,add_zero,zero_add]
    · change FullSlots p g (a (s (s (s t)))) TreeN.two
      rw [eq₃]
      exact .skip (.keep hw₁.1 hw₁.2 (.keep hv₁.1 hv₁.2 (blanks p g _)))
end CNNA.PaperEBreach
