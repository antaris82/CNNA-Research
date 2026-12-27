import Phase3_0271.RegrowthEnd

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.DotActiveDetector
namespace CNNA.PaperERegeneration
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Ready" => ffDRPPhaseReady

private theorem yield_upper {z : F} (h : 𝟘 ≤ z) : yield z ≤ (𝟙+𝟙)*z := by
    have hr : response z ≤ z := by
        apply TreeR.le_of_not_lt
        intro hl
        have h₁ := TreeR.le_trans (TreeR.le_of_lt hl) (response_hi z)
        have e : response z = z := r84C_clampR_fixed 𝟙 TOField.zero_le_one _ h h₁
        rw [e] at hl
        exact TreeR.lt_irrefl _ hl
    have t := TreeR.add_le_add_right ((𝟙+𝟙:F) + -response z) (response_lo z)
    rw [zero_add,add_left_comm,add_neg_cancel,add_zero] at t
    have q := TreeR.mul_le_mul_of_nonneg_left (response_lo z) t
    have two : (𝟘:F) ≤ 𝟙+𝟙 := by
        have u := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
            (TreeR.le_of_lt TreeR.zero_lt_one)
        rwa [add_zero] at u
    rw [mul_comm (response z) (𝟙+𝟙)] at q
    exact TreeR.le_trans q (TreeR.mul_le_mul_of_nonneg_left two hr)

def factor (κ : F) := 𝟙 + (𝟙+𝟙)*κ

def bound (κ : F) : TreeN → F
  | [] => 𝟙+𝟙
  | _::n => factor κ * bound κ n

private theorem factor_pos {κ : F} (hk : 𝟘 ≤ κ) : 𝟘 < factor κ := by
    have h := TreeR.add_le_add_left (𝟙:F) (TreeR.add_le_add hk hk)
    rw [add_zero,add_zero] at h
    rw [factor,right_distrib,one_mul]
    exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one h

private theorem bound_pos {κ : F} (hk : 𝟘 ≤ κ) (n : TreeN) : 𝟘 < bound κ n := by
    induction n with
    | nil =>
        have t := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
        rw [zero_add] at t
        exact TreeR.lt_trans TreeR.zero_lt_one t
    | cons h n ih => exact TreeR.mul_pos (factor_pos hk) ih

private theorem tiny {b : F} (hb : 𝟘 < b) : ∃ x : F, 𝟘 < x ∧ x < 𝟙 ∧ b*x < 𝟙 := by
    have hu := TreeR.add_lt_add_right (𝟙:F) hb
    rw [zero_add] at hu
    have hd := TreeR.lt_trans TreeR.zero_lt_one hu
    obtain ⟨x,hx⟩ := TreeR.exists_inv_of_apart (Or.inr hd : RApart _ 𝟘)
    have hpos : 𝟘 < x := by
        rw [mul_comm] at hx
        rcases TreeR.apart_of_mul_eq_one hx with ha|ha
        · have hf := TreeR.mul_lt_mul_of_pos_left hd ha
          rw [mul_zero,mul_comm,hx] at hf
          exact False.elim (TreeR.not_lt_of_le (TreeR.le_of_lt TreeR.zero_lt_one) hf)
        · exact ha
    have h₁ := TreeR.mul_lt_mul_of_pos_left hpos hu
    rw [mul_one,mul_comm,hx] at h₁
    have h₂ := TreeR.add_lt_add_right b TreeR.zero_lt_one
    rw [zero_add,add_comm] at h₂
    have h₃ := TreeR.mul_lt_mul_of_pos_left hpos h₂
    rw [mul_comm x b,mul_comm x (b+𝟙),hx] at h₃
    exact ⟨x,hpos,h₁,h₃⟩

variable (p : N) (g : FFLateralSite)

theorem renew_upper {κ : F} (hk : 𝟘 ≤ κ) {v : H p} (h : Live p g v) :
    lamp p g (renew p g κ v) ≤ factor κ * lamp p g v := by
    have hv := (lamp_bounds p g h).1
    have hl := TreeR.add_le_add_right (𝟙 + -lamp p g v) hv
    rw [zero_add,add_left_comm,add_neg_cancel,add_zero] at hl
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (yield_nonneg (κ * lamp p g v)) hl
    rw [mul_one,mul_comm] at h₁
    rw [renew,contact_balance p g _ _ h,factor,right_distrib 𝟙 ((𝟙+𝟙)*κ),one_mul,mul_assoc]
    exact TreeR.add_le_add_left _ (TreeR.le_trans h₁ (yield_upper (prod_nonneg hk hv)))

def start_cell (x : F) := contact p g 𝟙 x (Ready p g)

theorem fresh_upper {κ x : F} (hk : 𝟘 ≤ κ) (hx : 𝟘 ≤ x) (n : TreeN) :
    lamp p g (orbit p g κ (start_cell p g x) n) ≤ bound κ n * x := by
    induction n with
    | nil =>
        change lamp p g (start_cell p g x) ≤ (𝟙+𝟙)*x
        rw [start_cell,lamp_fresh,one_mul]
        exact yield_upper hx
    | cons i n ih =>
        cases i
        have hw : Live p g (start_cell p g x) := live_contact p g _ _ (ready_live p g)
        have ht := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (factor_pos hk)) ih
        rw [← mul_assoc] at ht
        exact TreeR.le_trans (renew_upper p g hk (live_orbit p g κ hw n)) ht

theorem delayed {κ : F} (hk : 𝟘 ≤ κ) (n : TreeN) :
    ∃ x : F, 𝟘 < x ∧ x < 𝟙 ∧ 𝟘 < lamp p g (start_cell p g x) ∧
        lamp p g (orbit p g κ (start_cell p g x) n) < 𝟙 := by
    obtain ⟨x,hx,h₁,h₂⟩ := tiny (bound_pos hk n)
    have e : response x = x :=
        r84C_clampR_fixed 𝟙 TOField.zero_le_one _ (TreeR.le_of_lt hx) (TreeR.le_of_lt h₁)
    refine ⟨x,hx,h₁,?_,TreeR.lt_of_le_of_lt (fresh_upper p g hk (TreeR.le_of_lt hx) n) h₂⟩
    rw [start_cell,lamp_fresh,one_mul]
    have t := response_le_yield x
    rw [e] at t
    exact TreeR.lt_of_lt_of_le hx t

theorem never_finishes {κ : F} (hk : 𝟘 ≤ κ) (h₁ : κ ≤ 𝟙) :
    ∃ x : F, 𝟘 < x ∧ x < 𝟙 ∧ 𝟘 < lamp p g (start_cell p g x) ∧
        ∀ n : TreeN, lamp p g (orbit p g κ (start_cell p g x) n) < 𝟙 := by
    obtain ⟨x,hx,h₂,h₃,h₄⟩ := delayed p g hk o
    exact ⟨x,hx,h₂,h₃,unfinished p g hk h₁ (live_contact p g _ _ (ready_live p g)) h₄⟩

end CNNA.PaperERegeneration
