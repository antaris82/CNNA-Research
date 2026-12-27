import Phase3_0271.RegrowthEnd

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration
namespace CNNA.PaperECompletion
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "num" => (TreeR.natR : TreeN → F)
local notation "D" => (𝟙+𝟙:F)

def amplifier (κ : F) : TreeN → F
  | [] => 𝟙
  | _::n => κ * amplifier κ n

theorem num_nonneg (t : TreeN) : 𝟘 ≤ num t :=
    (TreeR.natR_le_iff o t).1 (TreeN.zero_le t)

theorem twice_pos : (𝟘:F) < D := by
    have e := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
    rw [zero_add] at e
    exact TreeR.lt_trans TreeR.zero_lt_one e

theorem amplifier_pos {κ : F} (hκ : 𝟙 < κ) (n : TreeN) : 𝟘 < amplifier κ n := by
    induction n with
    | nil => exact TreeR.zero_lt_one
    | cons h n ih => exact TreeR.mul_pos (TreeR.lt_trans TreeR.zero_lt_one hκ) ih

theorem bernoulli {κ : F} (hκ : 𝟙 < κ) (n : TreeN) :
    𝟙 + num n * (κ + -𝟙) ≤ amplifier κ n := by
    have hpos : (𝟘:F) < κ + -𝟙 := by
        have h := TreeR.add_lt_add_right (-𝟙) hκ
        rwa [add_neg_cancel] at h
    induction n with
    | nil =>
        change 𝟙 + num o * (κ + -𝟙) ≤ 𝟙
        rw [show num o = 𝟘 from rfl,zero_mul,add_zero]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        have h₀ := TreeR.mul_le_mul_of_nonneg_left (num_nonneg n) (TreeR.le_of_lt hpos)
        rw [mul_zero] at h₀
        have h₁ := TreeR.add_le_add_left (𝟙:F) h₀
        rw [add_zero] at h₁
        have h₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos)
            (TreeR.le_trans h₁ ih)
        rw [mul_one,right_distrib,neg_mul,one_mul] at h₂
        have h₃ := TreeR.add_le_add h₂ ih
        rw [add_assoc (κ*amplifier κ n),neg_add_cancel,add_zero] at h₃
        change 𝟙 + num (s n) * (κ + -𝟙) ≤ κ * amplifier κ n
        rw [← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,
            add_comm (num n * _),add_left_comm]
        exact h₃

theorem deadline {κ : F} (hk : 𝟙 < κ) (t : TreeN) :
    ∃ d : TreeN, D*(num t+num t) < amplifier κ d := by
    have hpos : (𝟘:F) < κ + -𝟙 := by
        have h := TreeR.add_lt_add_right (-𝟙) hk
        rwa [add_neg_cancel] at h
    obtain ⟨di,hi⟩ := TreeR.exists_inv_of_apart (Or.inr hpos : RApart _ 𝟘)
    obtain ⟨n,hn⟩ := TreeR.archimedean (di*(D*(num t+num t)))
    have h := TreeR.mul_lt_mul_of_pos_left hpos hn
    rw [← mul_assoc,hi,one_mul,mul_comm (κ + -𝟙)] at h
    have hu := TreeR.add_le_add_right (num n*(κ + -𝟙)) (TreeR.le_of_lt TreeR.zero_lt_one)
    rw [zero_add] at hu
    exact ⟨n,TreeR.lt_of_lt_of_le h (TreeR.le_trans hu (bernoulli hk n))⟩

variable (p : N) (g : FFLateralSite)

theorem growing {κ : F} (hk : 𝟙 < κ) {v : H p} (h : Live p g v)
    (d : TreeN) (hl : lamp p g (orbit p g κ v d) < 𝟙) :
    amplifier κ d * lamp p g v ≤ lamp p g (orbit p g κ v d) := by
    have hκ := TreeR.le_of_lt (TreeR.lt_trans TreeR.zero_lt_one hk)
    induction d with
    | nil =>
        change (𝟙:F) * lamp p g v ≤ lamp p g v
        rw [one_mul]
        exact TreeR.le_refl _
    | cons i d ih =>
        cases i
        have hv := live_orbit p g κ h d
        have h₀ := ih (TreeR.lt_of_le_of_lt (renew_mono p g κ hv) hl)
        have h₁ := TreeR.mul_le_mul_of_nonneg_left hκ h₀
        rw [← mul_assoc] at h₁
        exact TreeR.le_trans h₁ (renew_grow p g hκ hv hl)

theorem completed {κ : F} (hk : 𝟙 < κ) {v : H p} (h : Live p g v)
    (d : TreeN) (hl : 𝟙 ≤ amplifier κ d * lamp p g v) :
    Stored p g (orbit p g κ v (s d)) ∧ lamp p g (orbit p g κ v (s d)) = 𝟙 := by
    have hv := live_orbit p g κ h d
    have he : lamp p g (orbit p g κ v d) = 𝟙 := by
        apply TreeR.le_antisymm (lamp_bounds p g hv).2
        apply TreeR.le_of_not_lt
        intro hu
        exact TreeR.not_lt_of_le (TreeR.le_trans hl (growing p g hk h d hu)) hu
    apply saturated p g hv
    rw [he,mul_one]
    exact TreeR.le_of_lt hk

end CNNA.PaperECompletion
