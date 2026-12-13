import Phase3_0003.NamedProjectionLimit
import Phase3_0008.PairSpace
import Phase3_0008.PairedAlgebra
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import Rootless_F0_A0.PrimitiveOmegaCore
import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Phase3_0008.PairSpaceLaws
import Phase3_0006.ChainHilbert
import Phase3_0003.LimitGeometry
import Phase3_0002.Arity
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3i_ratio_le_one (b : TreeN) : r249M b * inv (r249P b) ≤ 𝟙 := by
  have hp : (𝟘 : QStar) < r249P b := natCast_pos (TreeN.zero_lt_succ _)
  have hle : r249M b ≤ r249P b := by
    change r249M b ≤ 𝟙 + r249M b
    rw [add_comm (𝟙 : QStar) (r249M b)]
    exact TOField.le_add_of_nonneg_right TOField.zero_le_one
  have h := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (r249C_iP_pos b)) hle
  rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hp)] at h
  exact h

theorem p3i_arity_factor_lt_one (b k : TreeN) : p3bArityFactor b k < 𝟙 := by
  unfold p3bArityFactor
  have h0 := TOField.le_of_lt (r249C_iP_pos b)
  have hm := TOField.natCast_nonneg (K := QStar) (TreeN.succ b)
  have h1 := TOField.mul_le_mul h0 (r249C_iP_le_half b) (TOField.mul_nonneg hm h0) (p3i_ratio_le_one b)
  rw [mul_one] at h1
  have h2 := TOField.mul_le_mul (r249C_norm_nonneg b k) (r249C_norm_le b k) (TOField.mul_nonneg h0 (TOField.mul_nonneg hm h0)) h1
  have h3 : r249CFourThirds * r242HalfQ < (𝟙 : QStar) := by decide +kernel
  exact TOField.lt_of_le_of_lt h2 h3

theorem p3i_initial_tail_factor (b k : TreeN) : p3cTailQ b k b = r249NormSq b k * p3bArityFactor b k := by
  unfold p3cTailQ p3bArityCoefficient
  rw [mul_right_comm (p3bArityFactor b k) (r249M b) (r249NormSq b k),mul_assoc (p3bArityFactor b k * r249NormSq b k),
    mul_inv_cancel' (TField.natCast_succ_ne_zero (K := QStar) b),mul_one,mul_comm]

theorem p3i_initial_tail_ne_norm (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    p3cTailQ b (Word.depth (x::ρ)) b ≠ r249NormSq b (Word.depth (x::ρ)) := by
  intro h
  rw [p3i_initial_tail_factor] at h
  let N := r249NormSq b (Word.depth (x::ρ))
  have hN : N ≠ 𝟘 := LocalStar.ne_zero_of_pos (r249C_norm_pos b x ρ)
  change N * p3bArityFactor b (Word.depth (x::ρ)) = N at h
  have hh := congrArg (fun q : QStar => inv N * q) h
  change inv N * (N * p3bArityFactor b (Word.depth (x::ρ))) = inv N * N at hh
  rw [← mul_assoc,inv_mul_cancel' hN,one_mul] at hh
  exact TOField.ne_of_lt (p3i_arity_factor_lt_one b (Word.depth (x::ρ))) hh

theorem p3i_residual_pair_nonzero (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    omegaHaarCompletion_pair o (omegaHaarCompletion_difference o (r249Eta o b (x::ρ)) (p3cArityLimit o b (x::ρ))) (r249Eta o b (x::ρ)) ≠ 𝟘 := by
  intro h0
  let U := r249Eta o b (x::ρ)
  let L := p3cArityLimit o b (x::ρ)
  have hUL : omegaHaarCompletion_pair o U L = omegaHaarCompletion_pair o L L := by
    apply CRing.eq_of_add_neg_eq_zero
    rw [← omegaHaarCompletion_pair_difference_left]
    exact p3f_residual_pair_limit o b (x::ρ)
  have hLL : omegaHaarCompletion_pair o L L = TreeR.ofQ (p3cTailQ b (Word.depth (x::ρ)) b) := by
    rw [omegaHaarCompletion_pair_self]
    exact p3c_arity_limit_energy o b (x::ρ)
  change omegaHaarCompletion_pair o (omegaHaarCompletion_difference o U L) U = 𝟘 at h0
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_comm o L U,hUL,hLL] at h0
  change omegaHaarCompletion_pair o (r249Eta o b (x::ρ)) (r249Eta o b (x::ρ)) + -TreeR.ofQ (p3cTailQ b (Word.depth (x::ρ)) b) = 𝟘 at h0
  rw [r249_eta_norm] at h0
  exact p3i_initial_tail_ne_norm b x ρ (TreeR.ofQ_injective (CRing.eq_of_add_neg_eq_zero h0)).symm

theorem p3i_ancestor_not_realized (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    ¬ p3hRealized o b x ρ (r249Eta o b (x::ρ)) :=
  p3h_ancestor_not_realized_of_pair_ne o b x ρ (p3i_residual_pair_nonzero o b x ρ)

theorem p3i_pair_not_surjective (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    ¬ Function.Surjective (p3hPairRealize o b x ρ) := by
  intro h
  exact p3i_ancestor_not_realized o b x ρ ((p3h_pair_realize_image o b x ρ _).1 (h _))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3i_arity_factor_lt_one
#print axioms LocalStar.Rootless.p3i_initial_tail_factor
#print axioms LocalStar.Rootless.p3i_initial_tail_ne_norm
#print axioms LocalStar.Rootless.p3i_residual_pair_nonzero
#print axioms LocalStar.Rootless.p3i_ancestor_not_realized
#print axioms LocalStar.Rootless.p3i_pair_not_surjective
