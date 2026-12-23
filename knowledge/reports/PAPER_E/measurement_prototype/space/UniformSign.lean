import Ranging

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "Z" => TreeZ
local notation "zN" => TreeZ.ofN
local notation "num" => (TreeR.natR : TreeN → F)
local infix:50 " <ₚ " => TreeN.PathLT

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem sufficient {f : Z → F} {m d : TreeN} {e x y : F}
    (hf : Fixed f d) (he : 𝟘 ≤ e) (l : -e ≤ y + -x) (h : y + -x ≤ e)
    (sep : e < baseline f (m+d)) (short : (num m+num m)+e < num d)
    (Λ : Lorentz) (z : V) :
    pairAt f (m+d) (m+d) (m+d) x y Λ z < 𝟘 ∧
    𝟘 < pairAt f (m+d) m ((m+d)+d) x y Λ z := by
  apply signs he l h sep _ Λ z
  have hh := TreeR.add_le_add_right e (shorter hf m)
  rw [natR_add m d,← add_assoc (num m),add_assoc _ (num d),add_comm (num d) e,
    ← add_assoc _ e] at hh
  exact TreeR.lt_of_le_of_lt hh (TreeR.add_lt_add_right _ short)

def Every (m d : TreeN) (Λ : Lorentz) (z : V) : Prop :=
  ∀ f, Fixed f d → 𝟘 < baseline f (m+d) →
    pairAt f (m+d) (m+d) (m+d) 𝟘 𝟘 Λ z < 𝟘 ∧
    𝟘 < pairAt f (m+d) m ((m+d)+d) 𝟘 𝟘 Λ z

theorem uniform_iff (m d : TreeN) (hm : o <ₚ m) (Λ : Lorentz) (z : V) :
    Every m d Λ z ↔ m+m <ₚ d := by
  constructor
  · intro test
    obtain ⟨hf,hr⟩ := sharp m d
    have pos := cast_pos hm
    have hp := plus_pos pos (cast_pos (TreeN.add_pos_left d hm))
    have hb : 𝟘 < baseline (chart d o) (m+d) := by rw [hr]; exact hp
    have t := (test _ hf hb).2
    rw [pairAt,covariance,axial,← baseline,hr,(offsets m d 𝟘 𝟘).2] at t
    simp only [neg_zero,zero_add] at t
    rcases TreeN.le_or_lt d (m+m) with h|h
    · have h₀ := embed (zpos d)
      rw [emb_zero,← natR_eq_ofZR] at h₀
      have h₁ := embed (TreeZ.ofN_le_ofN h)
      rw [← natR_eq_ofZR,← natR_eq_ofZR,natR_add] at h₁
      have h₂ := TreeR.add_le_add_right (num d) h₁
      rw [add_assoc (num m),← natR_add m d] at h₂
      have h₃ := TreeR.add_le_add_right (-(num m + num (m+d))) h₂
      rw [add_neg_cancel] at h₃
      have h₄ := TreeR.add_le_add h₀ h₀
      rw [zero_add] at h₄
      have h₅ := TreeR.add_le_add h₄ (TreeR.le_of_lt hp)
      rw [zero_add] at h₅
      have h₆ := TreeR.mul_le_mul_of_nonneg_left h₅ h₃
      rw [mul_zero] at h₆
      exact False.elim (TreeR.not_lt_of_le h₆ t)
    · exact h
  · intro h f hf hp
    have h₀ := cast_lt h
    rw [natR_add] at h₀
    exact sufficient hf (TreeR.le_refl 𝟘) (by rw [neg_zero,zero_add]; exact TreeR.le_refl _)
      (by rw [neg_zero,zero_add]; exact TreeR.le_refl _) hp (by rw [add_zero]; exact h₀) Λ z

theorem calibrated_test (p : N) (c : Site) (b : TreeN) :
    ∃ T R : H p → H p, Native p c (coin b) (coin b) T R ∧
      ∀ m d, o <ₚ m → o <ₚ d →
      Routes p c T m d ∧
      (∀ x, (Stamp p c T d x (m+d) m ↔ x = -zN (m+d)) ∧
            (Stamp p c T d x (m+d) ((m+d)+d) ↔ x = zN (m+d))) ∧
      ∀ Λ z, Every m d Λ z ↔ m+m <ₚ d := by
  obtain ⟨T,R,h,hs⟩ := routes p c b
  exact ⟨T,R,h,fun m d hm hd => ⟨hs m d hm,decoded h (hs m d hm) hd,uniform_iff m d hm⟩⟩

end CNNA.PaperESpace
