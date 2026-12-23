import Action13Clock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperEPrototype
open LocalStar.Rootless.RegisterExistingComplex LocalStar.Rootless.PortBridge
open CNNA.PaperEPilot
namespace CNNA.PaperEAction
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "R" => ffFoilAdjacentCoord o
local notation "T" => omegaRealTwo
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 130000
set_option maxRecDepth 8192

open CNNA.PaperESource (Machine)
open CNNA.SixArm (Site)
open CNNA.PaperETrigger (unaltered)
open CNNA.DotActiveDetector (fraction)

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n : TreeN)

open CNNA.NullScreen

/-- An optional action calibration. The input factors are the energy of a
    unit pilot, the duration per pilot turn and the action per area unit. -/
def Matching (ε τ α : F) := ε*τ = α*h

theorem action_units {ε τ : F} (he : 𝟘 < ε) (ht : 𝟘 < τ) :
    ∃ α, 𝟘 < α ∧ Matching ε τ α ∧ ∀ β, Matching ε τ β → β = α := by
  let α := ε*τ*ffFoilAdjacentNormalizer o
  have heq : α*h = ε*τ := by
    rw [show α = ε*τ*ffFoilAdjacentNormalizer o from rfl,mul_assoc,mul_comm _ h,h_normalizes,mul_one]
  have hp := TreeR.mul_pos he ht
  have hα : 𝟘 < α := c109_pos_of_mul_pos h_positive (by rwa [heq])
  refine ⟨α,hα,heq.symm,fun β hb => ?_⟩
  apply TreeR.mul_left_cancel_of_apart (Or.inr h_positive : RApart h 𝟘)
  rw [mul_comm h β,mul_comm h α,heq]
  exact Eq.symm hb

theorem change_scale {ε τ α γ η : F} (hm : Matching ε τ α) (hi : η*γ = 𝟙) :
    Matching (η*ε) (γ*τ) α := by
  rw [Matching,mul_mul_mul_comm,hi,one_mul]
  exact hm

theorem fixed_action {ε τ α β : F} (ht : 𝟘 < τ) (hm : Matching ε τ α) (hw : Matching β τ α) :
    ε = β := by
  apply TreeR.mul_left_cancel_of_apart (Or.inr ht : RApart τ 𝟘)
  rw [mul_comm τ ε,mul_comm τ β]
  exact Eq.trans hm (Eq.symm hw)

/-- Holding the time calibration fixed leaves infinitely many possibilities
    for the energy scale. Each has a unique compatible area calibration. -/
theorem freedom {ε τ δ : F} (he : 𝟘 < ε) (ht : 𝟘 < τ) (hd : 𝟘 < δ) :
    ∃ α β, 𝟘 < α ∧ 𝟘 < β ∧ Matching ε τ α ∧ Matching δ τ β ∧ (α=β ↔ ε=δ) := by
  obtain ⟨α,ha,hm,hu⟩ := action_units he ht
  obtain ⟨β,hb,hw,_⟩ := action_units hd ht
  exact ⟨α,β,ha,hb,hm,hw,fun e => fixed_action ht hm (e.symm ▸ hw),fun e => (hu β (e.symm ▸ hw)).symm⟩

theorem calibrated (hg : ofQ (gain n) ≤ K) {i j d : TreeN} (hd : o ≠ d)
    (hi : event m g K q n i) (hj : event m g K q n j) (he : j=i+d)
    (Λ : Lorentz) (z : R175Coordinates) (x τ ε α : F) :
    ε*time m g K q n Λ z x τ i j = α*sweptBetween m g K q n (s i) d ↔ Matching ε τ α := by
  have hh := (stamped m g K q n hg hi hj he Λ z x).1
  have hn : num d ≠ 𝟘 := by
    intro hz
    have hx : num d ≤ num o := by rw [natR_zero,hz]; exact TreeR.le_refl _
    exact hd (TreeN.le_antisymm (TreeN.zero_le d) ((TreeR.natR_le_iff _ _).2 hx))
  rw [time_eq m g K q n hg hi hj he,hh,Matching,mul_comm (num d) h,← mul_assoc,← mul_assoc,
    mul_comm (ε*τ),mul_comm (α*h)]
  exact ⟨TreeR.mul_left_cancel_of_ne hn,fun e => by rw [e]⟩

/-- The area scale is independent of port amplitude, the measured area
    itself is quadratic. This is a different freedom from changing units. -/
theorem amplitude (p : N) (a : F) :
    E p (port p a 𝟘) = a*a ∧ area p (port p a 𝟘) (blade p (port p a 𝟘)) = h*(a*a) := by
  rw [swept,← omegaHaarCompletion_pair_self,port_inner,zero_mul,add_zero]
  exact ⟨rfl,rfl⟩

theorem below (p : N) :
    let v := port p c109Half 𝟘
    𝟘 < area p v (blade p v) ∧ area p v (blade p v) < h := by
  have ht := TreeR.add_lt_add_right c109Half c109_half_pos
  rw [zero_add,c109_half_double] at ht
  have hs := TreeR.mul_lt_mul_of_pos_left c109_half_pos ht
  rw [mul_one] at hs
  have hu := TreeR.mul_lt_mul_of_pos_left h_positive (TreeR.lt_trans hs ht)
  rw [mul_one] at hu
  dsimp only
  rw [(amplitude p c109Half).2]
  exact ⟨TreeR.mul_pos h_positive (TreeR.mul_pos c109_half_pos c109_half_pos),hu⟩

end CNNA.PaperEAction
