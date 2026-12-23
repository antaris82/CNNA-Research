import ArmRate
import ActualReturns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperEActivation CNNA.DotActiveDetector
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit
namespace CNNA.PaperETracking

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "Y" => CNNA.PaperEActivation.drive
local notation "num" => (TreeR.natR : TreeN → F)

variable {p : N} {c : Site} {W T R : H p → H p}
  {q : C} {n a b : TreeN} {z : TreeZ} {i : Bool} (g : FFLateralSite) {K : F}
open CNNA.PaperEPrototype.ReturnStep
local notation "Σt" => CNNA.PaperELag.total
local notation "μ" => CNNA.PaperELag.average
local notation "h2" => c109Half
theorem test_level (hg : 𝟙 ≤ K*P) :
    ∃ r : F, 𝟘 < r ∧ capacity (r,-r) = r*r ∧ r*r ≤ 𝟙 ∧ K*P*(r*r) ≤ h2 := by
  have hp := TreeR.lt_of_lt_of_le TreeR.zero_lt_one hg
  obtain ⟨x,hx⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart _ 𝟘)
  have h₀ := c109_pos_of_mul_pos hp (by rw [mul_comm,hx]; exact TreeR.zero_lt_one)
  let r := x*h2
  have hr : 𝟘 < r := TreeR.mul_pos h₀ c109_half_pos
  have hh : K*P*r = h2 := by unfold r;rw [← mul_assoc,hx,one_mul]
  have h₁ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hr) hg
  rw [mul_one,mul_comm r,hh] at h₁
  have h₂ := TreeR.add_le_add_right h2 (TreeR.le_of_lt c109_half_pos)
  rw [zero_add,c109_half_double] at h₂
  have hu := TreeR.le_trans h₁ h₂
  have hv := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hr) hu
  rw [mul_one] at hv
  refine ⟨r,hr,?_,TreeR.le_trans hv hu,?_⟩
  · change h2*(r*r+(-r)*(-r)) = r*r
    rw [neg_mul,mul_neg,neg_neg,left_distrib,half_split]
  · have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hv
    rwa [hh] at hl

theorem dim_source (hk : 𝟘 ≤ K) (h₀ : 𝟘 < capacity q) (h₁ : capacity q ≤ 𝟙)
    (h₂ : K*P*capacity q ≤ h2) :
    ceiling q ≤ P ∧ K*ceiling q < 𝟙 ∧ h2*h2 ≤ gap (K*ceiling q) := by
  have hl := TreeR.mul_lt_mul_of_pos_left h₀ ceiling_lt
  rw [mul_comm (capacity q),mul_comm (capacity q),ceiling_ideal,mul_assoc] at hl
  change ceiling q < P*capacity q at hl
  have ht := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) h₁
  rw [mul_one] at ht
  have h₃ := TreeR.mul_le_mul_of_nonneg_left hk (TreeR.le_of_lt hl)
  rw [← mul_assoc] at h₃
  have h₄ := TreeR.le_trans h₃ h₂
  have h₅ := TreeR.add_lt_add_right h2 c109_half_pos
  rw [zero_add,c109_half_double] at h₅
  refine ⟨TreeR.le_trans (TreeR.le_of_lt hl) ht,TreeR.lt_of_le_of_lt h₄ h₅,?_⟩
  have h₆ := TreeR.add_le_add_left h2 h₄
  rw [c109_half_double] at h₆
  have h₇ := TreeR.add_le_add_right (-(K*ceiling q)) h₆
  rw [add_assoc,add_neg_cancel,add_zero] at h₇
  have h₈ := TreeR.le_trans (TreeR.le_of_lt c109_half_pos) h₇
  apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h₇)
  rw [mul_comm h2]
  exact TreeR.mul_le_mul_of_nonneg_left h₈ h₇

theorem dim_response (hh : Native p c U U T R)
    (hk : 𝟘 ≤ K) (hg : 𝟙 ≤ K*P)
    (h₀ : 𝟘 < capacity q) (h₁ : capacity q ≤ 𝟙) (h₂ : K*P*capacity q ≤ h2) :
    (𝟘 < h2*capacity q) ∧
    (∀ i, ConvergesTo (μ (perBlock p g K q i)) (h2*capacity q)) ∧
    ∀ {i a n W z}, Captures p c q n W z i a → ∀ t r : TreeN,
      ∀ x ∈ (snapshot p c g W K q n z t r).used i, lamp p g x + h2*h2 ≤ 𝟙 := by
  obtain ⟨hc,hu,hl⟩ := dim_source hk h₀ h₁ h₂
  refine ⟨TreeR.mul_pos c109_half_pos h₀,arm_rate g hh hc hk hg,?_⟩
  intro i a n W z cap t r x hx
  exact TreeR.le_trans (TreeR.add_le_add_left _ hl) (captured_gap g cap hc hk hg hu t r x hx).1

end CNNA.PaperETracking
