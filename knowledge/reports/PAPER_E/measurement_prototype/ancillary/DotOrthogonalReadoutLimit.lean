import H12Auxiliary
import ConsolidatedR61.HaarCauchySchwarz

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.DotRenewBackAction
namespace CNNA.DotOrthogonalReadoutLimit

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local notation "Z" => omegaHaarCompletion_zero
local notation "T" => (𝟙+𝟙:F)
local notation "J" => c109Half

theorem dark_pair (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) (h : P p a x = Z p) :
    B p x (R p a y) = B p x y := by
  have hf : B p x (P p a y) = 𝟘 := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,h,omegaHaarCompletion_pair_zero_left]
  have he := congrArg (B p x) (omegaHaarCompletion_residual_decompose p a y)
  rw [omegaHaarCompletion_pair_add_right,hf,zero_add] at he
  exact he

theorem projected_dark_budget (p : N) (a : OmegaHaarAnchorIndex) (x y : H p)
    (hx : E p x = T) (hy : E p y = T) (hb : B p x y = 𝟙)
    (h : P p a x = Z p) :
    E p (P p a y) + J ≤ T := by
  have hc := r61C_haarPair_cauchySchwarz p x (R p a y)
  rw [dark_pair p a x y h,hb,one_mul,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,hx] at hc
  have hd := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hc
  rw [mul_one,← mul_assoc,left_distrib,mul_one,c109_half_double,one_mul] at hd
  have he := TreeR.add_le_add_left (E p (P p a y)) hd
  rw [← omegaHaarCompletion_reminimize_pythagoras,hy] at he
  exact he

theorem normalized_cap (p : N) (a : OmegaHaarAnchorIndex) (x y : H p)
    (hx : E p x = T) (hy : E p y = T) (hb : B p x y = 𝟙)
    (h : P p a x = Z p) :
    J*E p (P p a y) + J*J ≤ 𝟙 := by
  have h' := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (projected_dark_budget p a x y hx hy hb h)
  rw [left_distrib,left_distrib,mul_one,c109_half_double] at h'
  exact h'

theorem actual_partial_cap (p : N) (g : FFLateralSite) (a : OmegaHaarAnchorIndex)
    (U : H p → H p) (hU : ∀ x y, B p (U x) (U y) = B p x y)
    (h : P p a (U (ffDRPPhaseReady p g)) = Z p) :
    J*E p (P p a (U (CNNA.PaperERegeneration.Control.partialCell p g)))+J*J ≤ 𝟙 := by
  let v := CNNA.PaperERegeneration.Control.partialCell p g
  have hx : E p (U (ffDRPPhaseReady p g)) = T := by
    rw [← omegaHaarCompletion_pair_self,hU,ready_norm]
  have hy : E p (U v) = T := by
    rw [← omegaHaarCompletion_pair_self,hU,omegaHaarCompletion_pair_self]
    exact (live_contact p g (𝟙+𝟙) _ (ready_live p g)).2
  have hb : B p (U (ffDRPPhaseReady p g)) (U v) = 𝟙 := by
    rw [hU]
    exact (actual_partial_cross p g).1
  exact normalized_cap p a _ _ hx hy hb h

end CNNA.DotOrthogonalReadoutLimit
