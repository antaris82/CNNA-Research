import Phase3_0007.SquareSeries
import Phase3_0007.ChainCoordinates
import Phase3_0008.PairSpaceLaws
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G0j40PinnedRealEnergyAlgebra
import Rootless_F0_A0.PrimitiveOmegaCore
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import Phase3_0009.PairDynamics
import Phase3_0009.PairMasks
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpace
import Rootless_Global.G0j33LimitGradientEnergyBound

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "M" => p3iPairMask o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "A₊" => p3hPairAdd o b x ρ

theorem p3j_mask_contraction (s : TreeN → Bool) (A : H) : E (M s A) (M s A) ≤ E A A := by
  induction A using Quotient.ind with
  | _ D =>
    change omegaHaarCompletion_pair o (p3gBlockLimit o b x ρ (p3iBlockMask D s)) (p3gBlockLimit o b x ρ (p3iBlockMask D s)) ≤ omegaHaarCompletion_pair o (p3gBlockLimit o b x ρ D) (p3gBlockLimit o b x ρ D)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    apply omegaConverges_le_of_pointwise _ _ _ _
      (p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ (p3iBlockMask D s)))
      (p3g_strong_energy_converges o _ _ (p3g_block_limit_converges o b x ρ D))
    intro n
    rw [p3g_block_partial_energy,p3g_block_partial_energy]
    have h := p3i_mask_tail_le D.streams s TreeN.zero n (TreeN.zero_le n)
    change p3gSquareSum (p3gStreamCoeff (p3iMaskStreams D.streams s)) (p3gTwice n) + -𝟘 ≤ p3gSquareSum (p3gStreamCoeff D.streams) (p3gTwice n) + -𝟘 at h
    rw [neg_zero,add_zero,add_zero] at h
    exact h

theorem p3j_mask_complement (s : TreeN → Bool) (A : H) : A₊ (M s A) (M (fun i => !(s i)) A) = A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (A₊ (M s A) (M (fun i => !(s i)) A)) i = c A i
  rw [p3i_coeff_add,p3i_pair_mask_coeff,p3i_pair_mask_coeff]
  try dsimp only
  cases s i with
  | false => change 𝟘 + c A i = c A i; exact zero_add _
  | true => change c A i + 𝟘 = c A i; exact add_zero _

theorem p3j_mask_idempotent (s : TreeN → Bool) (A : H) : M s (M s A) = M s A := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c (M s (M s A)) i = c (M s A) i
  rw [p3i_pair_mask_coeff,p3i_pair_mask_coeff]
  cases s i <;> rfl

theorem p3j_commutator_upper (n m : TreeN) (A : H) :
    E (p3iPairCommutator o b x ρ n m A) (p3iPairCommutator o b x ρ n m A) ≤ (omegaRealTwo * omegaRealTwo) * E A A := by
  rw [p3i_pair_commutator_energy]
  exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _) (p3j_mask_contraction o b x ρ _ A)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3j_mask_contraction
#print axioms LocalStar.Rootless.p3j_mask_complement
#print axioms LocalStar.Rootless.p3j_mask_idempotent
#print axioms LocalStar.Rootless.p3j_commutator_upper
