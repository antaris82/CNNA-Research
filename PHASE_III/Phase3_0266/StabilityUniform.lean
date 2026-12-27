import Phase3_0266.StabilityLate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.LoadedContact (pilot)
open CNNA.InfiniteBlocks (trim)

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "U" => r85D_energyNorm
local notation "abs" => SComplex.absR
local notation "two" => (𝟙+𝟙 : F)
local notation "sqrt" => r84C_sqrtR

set_option maxHeartbeats 500000

variable (p : N) (c : Site) (b : TreeN)
local notation "Y" => trim p c
local notation "Q" => FullReturn.inletCut c.toPorts
local notation "O" => Radiative.orbit p c b
local notation "R" => Radiative.DonorReload.run p c b

theorem cut_norm (x : V p) (d : TreeN) : U p (Y x d) ≤ U p x := by
    apply r67C_le_of_sq_le _ _ (r85D_energyNorm_nonneg p x)
    rw [r85D_energyNorm_square,r85D_energyNorm_square]
    have h := omegaHaarCompletion_reminimize_pythagoras p (Q d) x
    change E p x = E p (P p (Q d) x)+E p (Y x d) at h
    have hh := TreeR.add_le_add_right (E p (Y x d)) (omegaHaarCompletion_energy_nonneg p (P p (Q d) x))
    rwa [zero_add,← h] at hh

theorem cut_dist_norm (x : V p) (d : TreeN) : dist p x (Y x d) = sqrt (E p (P p (Q d) x)) := by
    have h := trim_error p c x d
    apply TreeR.le_antisymm
    · apply r67C_le_of_sq_le _ _ (r84C_sqrtR_nonneg _)
      rw [h,r84C_sqrtR_square _ (omegaHaarCompletion_energy_nonneg p _)]
      exact TreeR.le_refl _
    · apply r67C_le_of_sq_le _ _ (dist_nn p _ _)
      rw [h,r84C_sqrtR_square _ (omegaHaarCompletion_energy_nonneg p _)]
      exact TreeR.le_refl _

def cutLimit (x : V p) (d : TreeN) (m : F) : F :=
    sqrt (E p (P p (Q d) x)) + (two*U p x)*
        sqrt ((two*rate (s d))*((pilot p c x*pilot p c x)*m))

theorem cut_budget_sqrt (x : V p) (d n : TreeN) (m : F) (hm : 𝟘 ≤ m)
    (h : ∀ j, inletMoment p c x j ≤ m) :
    budget p c x (Y x d) n ≤ sqrt ((two*rate (s d))*((pilot p c x*pilot p c x)*m)) := by
    have h2 : 𝟘 ≤ two := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    have hq := r84C_mul_nonneg h2 (TreeR.le_of_lt (rate_pos (s d)))
    have hh := r84C_mul_nonneg hq (r84C_mul_nonneg (omegaReal_square_nonneg (pilot p c x)) hm)
    have hw := TreeR.le_trans (cut_inlet_weighted p c x d n)
        (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _) (h n))
    apply r67C_le_of_sq_le _ _ (r84C_sqrtR_nonneg _)
    rw [r84C_sqrtR_square _ hh]
    exact TreeR.le_trans (cut_weighted p c x d n) (TreeR.mul_le_mul_of_nonneg_left hq hw)

theorem cut_explicit (x : V p) (d n : TreeN) (m : F) (hm : 𝟘 ≤ m)
    (h : ∀ j, inletMoment p c x j ≤ m) :
    tolerance p c x (Y x d) n ≤ cutLimit p c x d m := by
    unfold tolerance cutLimit
    rw [cut_dist_norm]
    have h2 : 𝟘 ≤ two := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (r84C_mul_nonneg h2 (r85D_energyNorm_nonneg p (Y x d)))
        (cut_budget_sqrt p c x d n m hm h)
    exact TreeR.add_le_add_left _ (TreeR.le_trans h₁ (by
        have ht := TreeR.mul_le_mul_of_nonneg_left h2 (cut_norm p c x d)
        have hu := TreeR.mul_le_mul_of_nonneg_left (r84C_sqrtR_nonneg ((two*rate (s d))*((pilot p c x*pilot p c x)*m))) ht
        rwa [mul_comm (sqrt _),mul_comm (sqrt _)] at hu))

theorem all_future_cut (x : V p) (d n : TreeN) (m : F) (hm : 𝟘 ≤ m)
    (h : ∀ j, inletMoment p c x j ≤ m) :
    dist p (O x n) (O (Y x d) n) ≤ cutLimit p c x d m ∧
    dist p (R x n) (R (Y x d) n) ≤ cutLimit p c x d m :=
    ⟨TreeR.le_trans (finite p c b x (Y x d) n) (cut_explicit p c x d n m hm h),
     TreeR.le_trans (reload_finite p c b x (Y x d) n) (cut_explicit p c x d n m hm h)⟩

end CNNA.RadiativeStability
