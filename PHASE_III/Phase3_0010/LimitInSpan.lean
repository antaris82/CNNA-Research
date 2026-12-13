import Phase3_0009.ApproximationClosure
import Phase3_0009.ProperSubspace
import Phase3_0004.ChainGeometry
import Phase3_0006.ChainHilbert
import Phase3_0003.LimitGeometry
import Phase3_0002.ArityChain
import Phase3_0002.Independence
import Phase3_0007.ChainCoordinates
import Phase3_0007.PairedSeries
import Phase3_0008.PairSpace
import Rootless_Global.G557HaarCompletionModuleLaws
import Rootless_Global.G554HaarCompletionScalarPairing
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G555HaarCompletionExactOrthogonality
import Phase3_0003.NamedProjectionLimit
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import ConsolidatedR73.HilbertBridges
import Rootless_F0_A0.PrimitiveOmegaCore
import Phase3_0002.Arity
import Phase3_0008.PairedAlgebra
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import Rootless_Global.G549HaarCompletionEnergyAlgebra
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G553HaarCompletionRealScaling
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "U" => r249Eta o b (x::ρ)
local notation "Y" => p3dStage o b (x::ρ)
local notation "Q" => p3dProjector o b (x::ρ)
local notation "D" => p3bPathIncrement o b (x::ρ)
local notation "e" => p3fUnitIncrement o b (x::ρ)
local notation "E" => omegaHaarCompletion_pair o
local notation "P" => (fun n => p3gFiniteProjection o b (x::ρ) (p3gPrefix n))

theorem p3j_limit_increment_coefficient (n : TreeN) : E (e n) L = E (e n) (D n) := by
  have hL : E (e n) L = E (e n) (Y (TreeN.succ n)) := by
    calc
      _ = E (Q (TreeN.succ n) (e n)) L := by rw [p3f_unit_projector_fixed o b (x::ρ) _ _ (TreeN.lt_succ_self n)]
      _ = E (e n) (Q (TreeN.succ n) L) := omegaHaarCompletion_reminimize_selfAdjoint o _ _ _
      _ = _ := congrArg (E (e n)) (p3c_arity_limit_projection o b (x::ρ) (TreeN.succ n))
  have h0 : E (e n) (Y n) = 𝟘 := by
    calc
      _ = E (e n) (Q n (Y n)) := by rw [p3d_stage_fixed o b (x::ρ) n n (TreeN.le_refl n)]
      _ = E (Q n (e n)) (Y n) := (omegaHaarCompletion_reminimize_selfAdjoint o _ _ _).symm
      _ = _ := by rw [p3f_unit_projector_killed o b (x::ρ) n n (TreeN.le_refl n),omegaHaarCompletion_pair_zero_left]
  change E (e n) L = E (e n) (omegaHaarCompletion_difference o (Y (TreeN.succ n)) (Y n))
  rw [omegaHaarCompletion_pair_difference_right,h0,neg_zero,add_zero,hL]

theorem p3j_limit_scaled_increment (n : TreeN) : omegaHaarCompletion_scale o (E (e n) L) (e n) = D n := by
  rw [p3j_limit_increment_coefficient]
  unfold p3fUnitIncrement
  rw [omegaHaarCompletion_pair_scale_left,p3f_increment_pair_rational,omegaHaarCompletion_scale_mul]
  rw [mul_right_comm,p3f_unit_scale_certificate b x ρ n,omegaHaarCompletion_scale_one]

theorem p3j_limit_prefix_stage (n : TreeN) : P n L = Y n := by
  have h : P n L = p3dPartialSum o b (x::ρ) n := by
    induction n with
    | nil => rfl
    | cons u n ih =>
      cases u
      change omegaHaarCompletion_add o (omegaHaarCompletion_scale o (E (e n) L) (e n)) (P n L) = omegaHaarCompletion_add o (p3dPartialSum o b (x::ρ) n) (D n)
      try dsimp only at ih ⊢
      rw [p3j_limit_scaled_increment o b x ρ n,ih,omegaHaarCompletion_add_comm]
  exact h.trans (p3d_partial_sum_stage o b (x::ρ) n)

theorem p3j_limit_prefix_modulus : p3iPrefixModulus o b x ρ L (p3bArityModulus b (Word.depth (x::ρ))) := by
  intro k n hn
  change r73HaarSqDist o L (P (p3gTwice n) L) ≤ _
  dsimp only
  rw [show p3gFiniteProjection o b (x::ρ) (p3gPrefix (p3gTwice n)) L = Y (p3gTwice n) from p3j_limit_prefix_stage o b x ρ (p3gTwice n)]
  change r73HaarSqDist o L (p3bPathProjection o b (b+p3gTwice n) (x::ρ)) ≤ _
  rw [p3c_arity_limit_exact_tail]
  apply TreeR.ofQ_le_ofQ
  apply p3b_arity_modulus_bound
  apply TreeN.le_trans hn
  apply TreeN.le_trans (p3g_le_twice n)
  rw [TreeN.add_comm b (p3gTwice n)]
  exact TreeN.le_add _ _

theorem p3j_limit_realized : p3hRealized o b x ρ L :=
  p3i_realized_of_prefix_modulus o b x ρ L _ (p3j_limit_prefix_modulus o b x ρ)

theorem p3j_limit_in_pair_image : ∃ A : P3hPairSpace o b x ρ, p3hPairRealize o b x ρ A = L :=
  (p3h_pair_realize_image o b x ρ L).2 (p3j_limit_realized o b x ρ)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3j_limit_increment_coefficient
#print axioms LocalStar.Rootless.p3j_limit_scaled_increment
#print axioms LocalStar.Rootless.p3j_limit_prefix_stage
#print axioms LocalStar.Rootless.p3j_limit_prefix_modulus
#print axioms LocalStar.Rootless.p3j_limit_realized
#print axioms LocalStar.Rootless.p3j_limit_in_pair_image
