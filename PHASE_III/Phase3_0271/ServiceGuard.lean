import Phase3_0271.H12Floor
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

def tickAt (κ K y : F) (xs : List (H p)) :=
    fresh p g P K y xs :: recoat p g κ xs

theorem tick_cost (κ K y : F) (xs : List (H p)) :
    cost p (tickAt p g κ K y xs) = (𝟙+𝟙) + cost p xs := by
    rw [tickAt,cost,fresh_cost,recoat_cost]

variable {K y : F} {xs : List (H p)}

theorem passive (hk : 𝟘 ≤ K) (h : y ≤ (mass p g xs+𝟙)*P) :
    fresh p g P K y xs = Ready p g := by
    apply contact_ready
    have hu := TreeR.add_le_add_right (-((mass p g xs+𝟙)*P)) h
    rw [add_neg_cancel] at hu
    have hw := TreeR.mul_le_mul_of_nonneg_left hk hu
    rwa [mul_zero] at hw

theorem paid (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (hu : y ≤ (mass p g xs+𝟙)*P + P) :
    y ≤ ((lamp p g (fresh p g P K y xs) + mass p g xs) + 𝟙)*P := by
    let a := (mass p g xs+𝟙)*P
    have hx := TreeR.add_le_add_right (-a) hu
    rw [add_right_comm a,add_neg_cancel,zero_add] at hx
    have h := TreeR.add_le_add_right a (yield_covers hk (TreeR.le_of_lt price_pos) hg hx)
    rw [add_assoc y,neg_add_cancel,add_zero] at h
    rw [fresh,fresh_lamp,add_assoc,right_distrib]
    exact h

theorem starts (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (hu : y ≤ (mass p g xs+𝟙)*P + P) (hl : (mass p g xs+𝟙)*P < y) :
    𝟘 < lamp p g (fresh p g P K y xs) := by
    have h := TreeR.lt_of_lt_of_le hl (paid p g hk hg hu)
    rw [add_assoc (lamp p g _),right_distrib (lamp p g _)] at h
    have u := TreeR.add_lt_add_right (-((mass p g xs+𝟙)*P)) h
    rw [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at u
    exact c109_pos_of_mul_pos price_pos u

theorem no_start_iff (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (hu : y ≤ (mass p g xs+𝟙)*P + P) :
    fresh p g P K y xs = Ready p g ↔ y ≤ (mass p g xs+𝟙)*P := by
    refine ⟨fun h => TreeR.le_of_not_lt (fun hf => ?_),passive p g hk⟩
    have z := starts p g hk hg hu hf
    rw [h,lamp_ready] at z
    exact TreeR.not_lt_of_le (TreeR.le_refl _) z

theorem deficit_iff (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P) (W J : F)
    (hu : W*P ≤ (mass p g xs+𝟙)*P + P) :
    fresh p g P K (W*P) xs = Ready p g ↔ J + -mass p g xs ≤ (J+𝟙) + -W := by
    rw [no_start_iff p g hk hg hu,CNNA.PaperECalibration.suble,
        add_right_comm (J+𝟙),← CNNA.PaperECalibration.suble,add_assoc J,add_comm (𝟙:F),neg_neg]
    constructor
    · intro h
      apply TreeR.add_le_add_left J
      apply TreeR.le_of_not_lt
      intro a
      have hh := TreeR.mul_lt_mul_of_pos_left price_pos a
      rw [mul_comm P,mul_comm P] at hh
      exact TreeR.not_lt_of_le h hh
    · intro h
      have a := TreeR.add_le_add_right (-J) h
      rw [add_right_comm,add_neg_cancel,zero_add,add_right_comm J,add_neg_cancel,zero_add] at a
      have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) a
      rwa [mul_comm P,mul_comm P] at hh

end CNNA.PaperEService
