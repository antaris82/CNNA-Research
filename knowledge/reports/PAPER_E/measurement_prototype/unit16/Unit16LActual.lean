import Unit16LCubic
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Limits
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "T" => PE.var (s (s (s (s o))))
local notation "K" => kernel

open CNNA.DotActiveDetector
open CNNA.PaperERegeneration.Control
def seed : F := amplitude J

theorem prepared (p : N) (g : FFLateralSite) :
    partialCell p g = cell p g J seed := by
  have half : (J:F) < 𝟙 := by
    have h := TreeR.add_lt_add_right J c109_half_pos
    rwa [zero_add,c109_half_double] at h
  have e : response J = J :=
    r84C_clampR_fixed 𝟙 TOField.zero_le_one J (TreeR.le_of_lt c109_half_pos) (TreeR.le_of_lt half)
  have ht : (𝟙+𝟙:F)*(J*J)=J := by
    rw [right_distrib,one_mul,← left_distrib,c109_half_double,mul_one]
  have hr : reserve J=J := by rw [reserve,e,← c109_half_double,add_assoc,add_neg_cancel,add_zero]
  rw [partialCell,contact_form,ht,hr]
  rfl

theorem seed_data (p:N) (g : FFLateralSite) :
    J*J+seed*seed=𝟙 ∧ 𝟘 < seed ∧ seed*seed=J+J*J := by
  have e := (Control.second p g).2.2
  rw [prepared,cell_lamp] at e
  have hv : 𝟘 ≤ seed := by
    unfold seed amplitude
    exact r84C_mul_nonneg (r84C_sqrtR_nonneg _) (r84C_sqrtR_nonneg _)
  have h : J ≤ seed := by
    apply r67C_le_of_sq_le J seed hv
    rw [e]
    have q := TreeR.add_le_add_right (J*J) (TreeR.le_of_lt c109_half_pos)
    rwa [zero_add] at q
  refine ⟨?_,TreeR.lt_of_lt_of_le c109_half_pos h,e⟩
  rw [e,add_left_comm,← left_distrib,c109_half_double,mul_one,c109_half_double]

theorem calibrated {p : N} (g : FFLateralSite) {n : TreeN} {f : H p → Bank p n} (hf : Protocol p n f) : 
    (∀ lit rest, Test lit rest →
        lamp p g (renew p g 𝟙 (partialCell p g)) ≤ lit (f (partialCell p g)) (f (partialCell p g)) →
        cost J seed*cost J seed ≤ lit (f (R p g)) (f (R p g))) ∧
    (∃ lit rest, Test lit rest ∧ lit (f (R p g)) (f (R p g)) = cost J seed*cost J seed ∧
       lit (f (partialCell p g)) (f (partialCell p g)) = lamp p g (renew p g 𝟙 (partialCell p g))) := by
  obtain ⟨h,hs,_⟩ := seed_data p g
  rw [prepared]
  exact ⟨fun _ _ hc goal => leakage g hf h c109_half_pos hs hc goal,sharp g hf h c109_half_pos hs⟩

end CNNA.PaperEUnit.Limits
