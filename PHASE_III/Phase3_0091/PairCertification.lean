import Rootless_Global.G593HaarFiniteEdgeProjection
import ConsolidatedR61.HaarCauchySchwarz
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "P" => r164EdgeProjection p F

theorem p3co_common_cut_pair (hF : NodupL F) (X Y : H) :
    E (D X (P X)) (D Y (P Y)) = E X Y + -E (P X) (P Y) := by
  have h : E (P X) Y = E (P X) (P Y) := by
    calc
      E (P X) Y = E (P (P X)) Y := congrArg (fun Z => E Z Y) (r164EdgeProjection_idem p F hF X).symm
      _ = E (P X) (P Y) := r164EdgeProjection_selfAdjoint p F (P X) Y
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,h,add_neg_cancel,neg_zero,add_zero,
    ← r164EdgeProjection_selfAdjoint p F X Y,h]

theorem p3co_common_cut_pair_bound (hF : NodupL F) (X Y : H) :
    (E X Y + -E (P X) (P Y)) * (E X Y + -E (P X) (P Y)) ≤
      E (D X (P X)) (D X (P X)) * E (D Y (P Y)) (D Y (P Y)) := by
  rw [← p3co_common_cut_pair p F hF X Y]
  exact r61C_haarPair_cauchySchwarz p _ _

theorem p3co_common_cut_nonorthogonal (hF : NodupL F) (X Y : H)
    (h : E (D X (P X)) (D X (P X)) * E (D Y (P Y)) (D Y (P Y)) <
      E (P X) (P Y) * E (P X) (P Y)) : E X Y ≠ 𝟘 := by
  intro hz
  have he := p3co_common_cut_pair_bound p F hF X Y
  rw [hz,zero_add,neg_mul_neg] at he
  exact TreeR.not_lt_of_le he h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3co_common_cut_pair
#print axioms LocalStar.Rootless.p3co_common_cut_pair_bound
#print axioms LocalStar.Rootless.p3co_common_cut_nonorthogonal
