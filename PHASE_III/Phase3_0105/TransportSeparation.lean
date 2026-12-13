import Phase3_0103.HistoryRobustness
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "E" => omegaHaarCompletion_energy p
local notation "Z" => omegaHaarCompletion_zero p
local notation "diff" => omegaHaarCompletion_difference p

theorem p3dc_fixed_kernel_pair_zero (a : OmegaHaarAnchorIndex) (X Y : H)
    (hx : P a X = X) (hy : P a Y = Z) : B X Y = 𝟘 := by
  calc
    B X Y = B (P a X) Y := congrArg (fun V => B V Y) hx.symm
    _ = B X (P a Y) := omegaHaarCompletion_reminimize_selfAdjoint p a X Y
    _ = 𝟘 := by rw [hy,omegaHaarCompletion_pair_zero_right]

theorem p3dc_orthogonal_difference_energy (X Y : H) (h : B X Y = 𝟘) :
    E (diff X Y) = E X + E Y := by
  have hy : B Y X = 𝟘 := (omegaHaarCompletion_pair_comm p Y X).trans h
  rw [← omegaHaarCompletion_pair_self p (diff X Y),omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,h,hy,
    neg_zero,add_zero,zero_add,neg_neg,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem p3dc_transport_separation (a : OmegaHaarAnchorIndex) (S T : H → H) (X : H)
    (hs : E (S X) = E X) (ht : E (T X) = E X)
    (hS : P a (S X) = Z) (hT : P a (T X) = T X) :
    E (diff (T X) (S X)) = E X + E X := by
  rw [p3dc_orthogonal_difference_energy p _ _ (p3dc_fixed_kernel_pair_zero p a _ _ hT hS),ht,hs]
end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dc_fixed_kernel_pair_zero
#print axioms LocalStar.Rootless.p3dc_orthogonal_difference_energy
#print axioms LocalStar.Rootless.p3dc_transport_separation
