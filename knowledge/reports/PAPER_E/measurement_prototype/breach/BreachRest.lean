import BreachLive
import BreachBData
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperERegeneration CNNA.PaperECompletion CNNA.PaperEExact.Four
namespace CNNA.PaperEBreach.Other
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
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)

inductive Complete : List (H p) → TreeN → Prop where
    | none : Complete [] o
    | dark {xs n} : Complete xs n → Complete (Ready p g :: xs) n
    | full {v xs n} : Live p g v → Stored p g v → lamp p g v = 𝟙 → Complete xs n →
        Complete (v::xs) (s n)

theorem clean {xs : List (H p)} (h : Dark p g xs) : Complete p g xs o := by
    induction xs with
    | nil => exact .none
    | cons v xs ih =>
        rw [h.1]
        exact .dark (ih h.2)

theorem complete_facts {xs : List (H p)} {n : TreeN} (h : Complete p g xs n) :
    mass p g xs = num n ∧ Tally p g xs n n ∧ FullSlots p g xs n ∧ Complete p g (recoat p g D xs) n := by
    induction h with
    | none => exact ⟨TreeR.natR_zero.symm,.none,.none,.none⟩
    | dark _ ih =>
        refine ⟨?_,.skip (lamp_ready p g) ih.2.1,.skip ih.2.2.1,?_⟩
        · rw [mass,lamp_ready,zero_add,ih.1]
        · change Complete p g (renew p g D (Ready p g) :: _) _
          rw [renew_dark]
          exact .dark ih.2.2.2
    | full h₁ h₂ h₃ _ ih =>
        have hh := saturated p g h₁ (κ := D) (by rw [h₃,mul_one];exact TreeR.le_of_lt d_gt)
        refine ⟨?_,.full h₃ ih.2.1,.keep h₂ h₃ ih.2.2.1,
            .full (live_contact p g _ _ h₁) hh.1 hh.2 ih.2.2.2⟩
        rw [mass,h₃,ih.1,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,add_comm]

def A (Y : TreeN → F) := tape p g D P K Y
variable {Y : TreeN → F} {t n : TreeN}

theorem stay (h : Complete p g (A p g Y t) n) (hy : Y (s t) ≤ P*(num n+𝟙)) :
    Complete p g (A p g Y (s t)) n := by
    have hh := complete_facts p g h
    change Complete p g (fresh p g P K (Y (s t)) (A p g Y t) :: recoat p g D (A p g Y t)) n
    rw [unlit p g (by rw [hh.1,mul_comm _ P];exact hy)]
    exact .dark hh.2.2.2

private theorem quiet (hy : Y (s t) = Y t) (ha : Y t ≤ (mass p g (A p g Y t)+𝟙)*P) :
    A p g Y (s t) = Ready p g :: recoat p g D (A p g Y t) ∧
        Y (s t) ≤ (mass p g (A p g Y (s t))+𝟙)*P := by
    have ht : A p g Y (s t) = Ready p g :: recoat p g D (A p g Y t) := by
        change fresh p g P K (Y (s t)) (A p g Y t) :: _ = _
        rw [hy,unlit p g ha]
        rfl
    have hm := (recoat_live p g D (tape_live p g D P K Y t)).2
    refine ⟨ht,?_⟩
    rw [hy,ht,mass,lamp_ready,zero_add,mul_comm _ P]
    rw [mul_comm _ P] at ha
    exact TreeR.le_trans ha (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos)
        (TreeR.add_le_add_right 𝟙 hm))

private theorem first (h : Complete p g (A p g Y t) n) {w z : F}
    (hy : Y (s t) = P*w) (hz : z = D*(w + -(num n+𝟙))) (hp : 𝟘 < z) (hu : z < 𝟙) :
    ∃ v xs, A p g Y (s t) = v::xs ∧ Complete p g xs n ∧ Live p g v ∧
        lamp p g v = yield z ∧ Y (s t) ≤ (mass p g (A p g Y (s t))+𝟙)*P := by
    let v := seed p g D P K Y t
    let xs := recoat p g D (A p g Y t)
    have hh := complete_facts p g h
    have hc : Complete p g xs n := hh.2.2.2
    have hr : A p g Y (s t) = v::xs := rfl
    have hv : lamp p g v = yield z := by
        change lamp p g (fresh p g P K (Y (s t)) (A p g Y t)) = _
        rw [hy,lamp_first,hh.1,← hz]
    have hw : w + -(num n+𝟙) ≤ yield z := by
        have h₀ : 𝟘 < w + -(num n+𝟙) := by apply clear d_pos;rw [mul_zero,←hz];exact hp
        have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt h₀) (TreeR.le_of_lt d_gt)
        rw [mul_one,mul_comm _ D,← hz] at h₁
        have h₂ := response_le_yield z
        have e : response z = z :=
            r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_of_lt hp) (TreeR.le_of_lt hu)
        rw [e] at h₂
        exact TreeR.le_trans h₁ h₂
    refine ⟨v,xs,hr,hc,seed_live p g D P K Y t,hv,?_⟩
    have he := TreeR.add_le_add_right (num n+𝟙) hw
    rw [add_assoc,neg_add_cancel,add_zero] at he
    rw [hy,hr,mass,hv,(complete_facts p g hc).1,add_assoc,mul_comm _ P]
    exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) he

theorem once (h : Complete p g (A p g Y t) n) {w z : F}
    (hy : Y (s t) = P*w) (hz : z = D*(w + -(num n+𝟙))) (hp : 𝟙 < D*z) (hu : z < 𝟙)
    (hs : Y (s (s t)) = Y (s t)) : Complete p g (A p g Y (s (s t))) (s n) := by
    have h₀ : 𝟘 < z := by apply clear d_pos;rw [mul_zero];exact TreeR.lt_trans TreeR.zero_lt_one hp
    obtain ⟨v,xs,he,hc,hv,hl,ha⟩ := first p g h hy hz h₀ hu
    have hn := response_le_yield z
    have e : response z = z :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_of_lt h₀) (TreeR.le_of_lt hu)
    rw [e] at hn
    have hg : 𝟙 ≤ D*lamp p g v := by
        rw [hl]
        exact TreeR.le_trans (TreeR.le_of_lt hp) (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt d_pos) hn)
    have hh := saturated p g hv hg
    rw [(quiet p g hs ha).1,he]
    exact .dark (.full (live_contact p g _ _ hv) hh.1 hh.2 (complete_facts p g hc).2.2.2)

theorem twice (h : Complete p g (A p g Y t) n) {w z : F}
    (hy : Y (s t) = P*w) (hz : z = D*(w + -(num n+𝟙))) (hp : 𝟘 < z) (hu : z < 𝟙)
    (h₂ : 𝟙 < D*(D*yield z)) (hs : Y (s (s t)) = Y (s t)) (ht : Y (s (s (s t))) = Y (s (s t))) :
    Complete p g (A p g Y (s (s (s t)))) (s n) := by
    obtain ⟨v,xs,he,hc,hv,hl,ha⟩ := first p g h hy hz hp hu
    have hg : 𝟙 ≤ D*lamp p g (renew p g D v) := by
        apply TreeR.le_of_not_lt
        intro hlt
        have hu₀ : lamp p g (renew p g D v) < 𝟙 := by
            apply clear d_pos
            rw [mul_one]
            exact TreeR.lt_trans hlt d_gt
        have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt d_pos)
            (renew_grow p g (TreeR.le_of_lt d_pos) hv hu₀)
        rw [hl] at hh
        exact TreeR.not_lt_of_le (TreeR.le_trans (TreeR.le_of_lt h₂) hh) hlt
    have hr : Live p g (renew p g D v) := live_contact p g D _ hv
    have hh := saturated p g hr hg
    have hu₀ := quiet p g hs ha
    have hd := (complete_facts p g (complete_facts p g hc).2.2.2).2.2.2
    rw [(quiet p g ht hu₀.2).1,hu₀.1,he]
    change Complete p g (Ready p g :: renew p g D (Ready p g) ::
        renew p g D (renew p g D v) :: recoat p g D (recoat p g D xs)) (s n)
    rw [renew_dark]
    exact .dark (.dark (.full (live_contact p g _ _ hr) hh.1 hh.2 hd))
end CNNA.PaperEBreach.Other
