import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_SpectralProjectors
import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R230_P55_COMMUTATOR.R230_RotationBridge
import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def r240QuaternaryIndex (o : OmegaNode TreeN.zero) : OmegaHaarAnchorIndex :=
  ⟨omegaStep TreeN.zero o TreeN.zero, TreeN.succ TreeN.one⟩

def r240SenaryDepthTwoIndex (o : OmegaNode TreeN.zero) : OmegaHaarAnchorIndex :=
  ⟨omegaStep TreeN.zero (omegaStep TreeN.zero o TreeN.zero) TreeN.zero,
    TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))⟩

def r240DepthTwoWitness (o : OmegaNode TreeN.zero) : R174Vector o :=
  omegaHaarCompletion_add o
    (omegaHaarCompletion_scale o (TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one))) (r229Witness o))
    (omegaHaarCompletion_scale o (TreeR.ofQ (eps (K := QStar) TreeN.one)) (r227BranchVector o TreeN.zero))

theorem r240_ancestor_witness_orthogonal (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_pair o (r229Witness o) (r227BranchVector o TreeN.zero) = 𝟘 := by
  have he := r229_E_middle_one_orthogonal o (r229Witness o) (r227BranchVector o TreeN.zero)
  have hb := r229_E_one_on_one o (r227BranchVector o TreeN.zero) (r227_angle_mode_one o).1.2
  rw [r229_middle_witness,hb] at he
  exact he

theorem r240_depth_two_fixed (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r240DepthTwoWitness o) = r240DepthTwoWitness o := by
  unfold r240DepthTwoWitness
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
    (r96E_P55 o).1.1,(r227_angle_mode_one o).1.1]

theorem r240_depth_two_pair_root (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_pair o (r229Witness o) (r240DepthTwoWitness o) =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ TreeN.one)) := by
  unfold r240DepthTwoWitness
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    r230_W_pair_one,r240_ancestor_witness_orthogonal,mul_one,mul_zero,add_zero]

theorem r240_depth_two_nonzero (o : OmegaNode TreeN.zero) :
    r240DepthTwoWitness o ≠ omegaHaarCompletion_zero o := by
  intro h
  have he := r240_depth_two_pair_root o
  rw [h,omegaHaarCompletion_pair_zero_right] at he
  exact (LocalStar.ne_zero_of_pos (eps_pos (K := QStar) (TreeN.succ TreeN.one)))
    (TreeR.ofQ_injective he.symm)

abbrev r240SixN : TreeN := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
local instance r240QDecEq : DecidableEq QStar := fun x y => decEqK x y

abbrev r240LambdaQ4 : QStar := inv (natCast r240SixN)
abbrev r240LambdaQ6 : QStar := eps (K := QStar) (TreeN.succ TreeN.one)

def r240RationalNormalizer (l : QStar) : TreeR QStar :=
  r84C_sqrtR (TreeR.ofQ (inv ((𝟙 + -l)*l)))

theorem r240_rational_normalizer (l : QStar) (hp : (𝟘 : QStar) < (𝟙 + -l)*l) :
    (r240RationalNormalizer l*r240RationalNormalizer l)*((𝟙 + -TreeR.ofQ l)*TreeR.ofQ l) = 𝟙 := by
  unfold r240RationalNormalizer
  rw [r84C_sqrtR_square _ (TreeR.ofQ_le_ofQ (TOField.le_of_lt (inv_pos hp)))]
  have he : TreeR.ofQ (inv ((𝟙 + -l)*l)*((𝟙 + -l)*l)) = (𝟙 : TreeR QStar) :=
    (congrArg TreeR.ofQ (inv_mul_cancel' (LocalStar.ne_zero_of_pos hp))).trans TreeR.ofQ_one
  simp only [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one] at he
  exact he

theorem r240_q4_trace (r : TreeR QStar) :
    r235Embed r235ThreeZ*((r240ModeCoord (TreeR.ofQ r240LambdaQ4) r).1+
      (r240ModeCoord (TreeR.ofQ r240LambdaQ4) r).1) = r235Embed (-r235FourZ) := by
  have hq : ((𝟙+𝟙+𝟙 : QStar)*(((𝟙+𝟙)*r240LambdaQ4 + -𝟙)+((𝟙+𝟙)*r240LambdaQ4 + -𝟙))) =
      -((𝟙+𝟙)+(𝟙+𝟙)) := by decide +kernel
  have he := congrArg (TreeR.ofQ (K := QStar)) hq
  simp only [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one] at he
  rw [r235_embed_three,r235_embed_neg,r235_embed_four]
  exact he

theorem r240_q6_trace (r : TreeR QStar) :
    (r240ModeCoord (TreeR.ofQ r240LambdaQ6) r).1+(r240ModeCoord (TreeR.ofQ r240LambdaQ6) r).1 = -𝟙 := by
  have hq : (((𝟙+𝟙 : QStar)*r240LambdaQ6 + -𝟙)+((𝟙+𝟙)*r240LambdaQ6 + -𝟙)) = -𝟙 := by decide +kernel
  have he := congrArg (TreeR.ofQ (K := QStar)) hq
  simp only [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_neg,TreeR.ofQ_one] at he
  exact he

theorem r240_quaternary_no_positive_period (o : OmegaNode TreeN.zero)
    (h : OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r240QuaternaryIndex o)
      (TreeR.ofQ r240LambdaQ4) (r229Witness o)) (n : TreeN) :
    ¬ (∀ X : R174Vector o, omegaHaarCompletion_responseIterate o (omegaHaarWitnessBinaryIndex o)
      (r240QuaternaryIndex o) (TreeN.succ n) X = X) := by
  have hp : (𝟘 : QStar) < (𝟙 + -r240LambdaQ4)*r240LambdaQ4 := by decide +kernel
  have hc : ∃ u v : TreeZ, (-r235FourZ)*u+TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.one))*v = 𝟙 :=
    ⟨-𝟙,-𝟙,by decide +kernel⟩
  exact r240_mode_no_positive_period o _ _ _ _ _ h (r240_rational_normalizer r240LambdaQ4 hp)
    (omegaHaarBinarySpectralVector_nonzero o) (-r235FourZ) TreeN.one (r240_q4_trace _) hc n

theorem r240_senary_depth_two_three_steps (o : OmegaNode TreeN.zero)
    (h : OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
      (TreeR.ofQ r240LambdaQ6) (r240DepthTwoWitness o)) :
    ∀ x y : TreeR QStar, omegaHaarCompletion_responseIterate o (omegaHaarWitnessBinaryIndex o)
      (r240SenaryDepthTwoIndex o) (TreeN.succ (TreeN.succ TreeN.one))
      (omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
        (r240RationalNormalizer r240LambdaQ6) (r240DepthTwoWitness o) x y) =
      omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
        (r240RationalNormalizer r240LambdaQ6) (r240DepthTwoWitness o) x y := by
  have hp : (𝟘 : QStar) < (𝟙 + -r240LambdaQ6)*r240LambdaQ6 := by decide +kernel
  exact r240_mode_three_steps o _ _ _ _ _ h (r240_rational_normalizer r240LambdaQ6 hp)
    (r240_depth_two_nonzero o) (r240_q6_trace _)

end LocalStar.Rootless
