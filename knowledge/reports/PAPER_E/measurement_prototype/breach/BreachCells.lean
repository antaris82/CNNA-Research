import BreachRatios
import H12Remainder
import H11Wave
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

theorem d_gt : (𝟙:F) < D := by
    have h := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
    rwa [zero_add] at h

theorem k_pos : (𝟘:F) < K :=
    c109_pos_of_mul_pos price_pos (by rw [gain_ok]; exact d_pos)

private theorem partial_control {x : F} (h : 𝟘 < x) (t : x < 𝟙) :
    x ≤ yield x ∧ yield x < 𝟙 ∧ 𝟘 < reserve x := by
    have hr : response x = x :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_of_lt h) (TreeR.le_of_lt t)
    have hc : 𝟘 < reserve x := by rw [reserve,hr]; exact gap_pos t
    have hs := response_le_yield x
    rw [hr] at hs
    have hv := TreeR.add_lt_add_right (fraction x) (TreeR.mul_pos hc hc)
    rw [zero_add,add_comm,fraction_complement] at hv
    exact ⟨hs,hv,hc⟩

private theorem as_gap {x y : F} (h : 𝟘 < x + -y) : y < x := by
    have h₀ := TreeR.add_lt_add_right y h
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at h₀

theorem early_lit : 𝟘 < eLamp ∧ eLamp < 𝟙 := by
    have h := partial_control e_range.1 e_range.2
    exact ⟨TreeR.lt_of_lt_of_le e_range.1 h.1,h.2.1⟩

theorem early_cell : 𝟙 < eWeight ∧ eWeight < D := by
    have hp : 𝟘 < eWeight + -𝟙 := by apply clear d_pos;rw [mul_zero];exact e_range.1
    have hq : eWeight + -𝟙 < 𝟙 := by
        apply clear d_pos
        rw [mul_one]
        exact TreeR.lt_trans e_range.2 d_gt
    have h₁ := TreeR.add_lt_add_right (𝟙:F) hq
    rw [add_assoc,neg_add_cancel,add_zero] at h₁
    exact ⟨as_gap hp,h₁⟩

theorem late_lit : 𝟘 < yield lControl ∧ yield lControl < 𝟙 ∧ 𝟙 < D*yield lControl := by
    have hr := TreeR.lt_trans TreeR.zero_lt_one l_range.1
    have hl : 𝟘 < lControl := by apply clear d_pos;rw [mul_zero];exact hr
    have h := partial_control hl l_range.2
    exact ⟨TreeR.lt_of_lt_of_le hl h.1,h.2.1,
        TreeR.lt_of_lt_of_le l_range.1 (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt d_pos) h.1)⟩

theorem crosses : eLamp + 𝟙 < lWeight := by
    have hr := TreeR.lt_trans TreeR.zero_lt_one l_range.1
    have hl : 𝟘 < lControl := by apply clear d_pos;rw [mul_zero];exact hr
    apply as_gap
    apply clear d_pos
    rw [mul_zero]
    exact hl

theorem late_cell : 𝟙 < lWeight ∧ lWeight < D := by
    have h := TreeR.add_lt_add_right (𝟙:F) early_lit.1
    rw [zero_add] at h
    exact ⟨TreeR.lt_trans h crosses,l_bound⟩

theorem fails : D + -lWeight < 𝟙 + -eLamp := by
    have h := TreeR.add_lt_add_right (-eLamp) crosses
    rw [add_right_comm,add_neg_cancel,zero_add] at h
    have t := TreeR.add_lt_add_right (𝟙:F) h
    have v := TreeR.add_lt_add_right (-lWeight) t
    rwa [add_right_comm (lWeight+ -eLamp) 𝟙 (-lWeight),add_right_comm lWeight,add_neg_cancel,zero_add,add_comm (-eLamp)] at v

variable (p : N) (g : FFLateralSite)

def Dark : List (H p) → Prop
    | [] => True
    | x::xs => x = Ready p g ∧ Dark xs

theorem dark_mass {xs : List (H p)} (h : Dark p g xs) : mass p g xs = 𝟘 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [mass,h.1,lamp_ready,ih h.2,zero_add]

theorem dark_recoat {xs : List (H p)} (h : Dark p g xs) : recoat p g D xs = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change renew p g D x :: recoat p g D xs = x :: xs
        rw [h.1,renew_dark,ih h.2]

theorem unlit {x : F} {xs : List (H p)} (h : x ≤ (mass p g xs+𝟙)*P) :
    fresh p g P K x xs = Ready p g := by
    have a := TreeR.add_le_add_right (-((mass p g xs + 𝟙)*P)) h
    rw [add_neg_cancel] at a
    have b := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt k_pos) a
    rw [mul_zero] at b
    exact contact_ready p g _ _ b

theorem silent {Y : TreeN → F} (hm : ∀ t, Y t ≤ Y (s t)) (t : TreeN) (ht : Y t ≤ P) :
    Dark p g (tape p g D P K Y t) := by
    induction t with
    | nil => exact trivial
    | cons d t ih =>
        cases d
        have h := ih (TreeR.le_trans (hm t) ht)
        change Dark p g (fresh p g P K (Y (s t)) (tape p g D P K Y t) ::
            recoat p g D (tape p g D P K Y t))
        rw [dark_recoat p g h]
        exact ⟨unlit p g (by rw [dark_mass p g h,zero_add,one_mul];exact ht),h⟩

theorem lamp_first (w : F) (xs : List (H p)) :
    lamp p g (fresh p g P K (P*w) xs) = yield (D*(w + -(mass p g xs+𝟙))) := by
    rw [fresh,fresh_lamp,mul_comm (mass p g xs+𝟙),← mul_neg,← left_distrib,← mul_assoc,gain_ok]

theorem early_renew {v : H p} (h : Live p g v) (hv : lamp p g v = eLamp) :
    let x := renew p g D v
    lamp p g x < 𝟙 ∧ 𝟙 < D * lamp p g x := by
    have hr : 𝟘 < reserve (D * lamp p g v) := by
        rw [hv]
        exact (partial_control (TreeR.mul_pos d_pos early_lit.1) y_range.2).2.2
    have ht := TreeR.mul_pos (gap_pos (show lamp p g v < 𝟙 by rw [hv]; exact early_lit.2))
        (TreeR.mul_pos hr hr)
    rw [← renew_gap p g D h] at ht
    have hu := as_gap ht
    have hm := renew_grow p g (TreeR.le_of_lt d_pos) h hu
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt d_pos) hm
    rw [← mul_assoc,hv] at hh
    exact ⟨hu,TreeR.lt_of_lt_of_le y_range.1 hh⟩
end CNNA.PaperEBreach
