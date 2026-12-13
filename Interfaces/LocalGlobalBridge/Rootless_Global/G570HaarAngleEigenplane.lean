import Rootless_Global.G569HaarAngleCompression
import Rootless_Global.G567HaarSkewOperatorBracket

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def OmegaHaarAngleMode (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) : Prop :=
  omegaHaarCompletion_reminimize p a U = U ∧
  omegaHaarAngle p a d U = omegaHaarCompletion_scale p l U

def omegaHaarAngleTransverse (p : OmegaNode TreeN.zero) (d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p d U) (omegaHaarCompletion_scale p l U)

theorem omegaHaarAngleMode_product (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d U) = omegaHaarCompletion_scale p l U := by
  have he := h.2
  unfold omegaHaarAngle at he
  rw [h.1] at he
  exact he

theorem omegaHaarAngleTransverse_projector_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_reminimize p a (omegaHaarAngleTransverse p d l U) = omegaHaarCompletion_zero p := by
  unfold omegaHaarAngleTransverse
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,h.1,
    omegaHaarAngleMode_product p a d l U h]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem omegaHaarAngleTransverse_orthogonal (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_pair p U (omegaHaarAngleTransverse p d l U) = 𝟘 := by
  calc
    _ = omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a U) (omegaHaarAngleTransverse p d l U) := by rw [h.1]
    _ = _ := by rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarAngleTransverse_projector_zero p a d l U h,omegaHaarCompletion_pair_zero_right]

theorem omegaHaarAngleMode_pair_projector (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_pair p U (omegaHaarCompletion_reminimize p d U) = l * omegaHaarCompletion_pair p U U := by
  calc
    _ = omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a U) (omegaHaarCompletion_reminimize p d U) := by rw [h.1]
    _ = _ := by rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarAngleMode_product p a d l U h,omegaHaarCompletion_pair_scale_right]

theorem omegaHaarAngleTransverse_projector (p : OmegaNode TreeN.zero) (d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p d (omegaHaarAngleTransverse p d l U) =
      omegaHaarCompletion_scale p (𝟙 + -l) (omegaHaarCompletion_reminimize p d U) := by
  unfold omegaHaarAngleTransverse
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_idem]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,right_distrib,one_mul,neg_mul]

theorem omegaHaarAngleMode_commutator (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_commutator p a d U = omegaHaarCompletion_neg p (omegaHaarAngleTransverse p d l U) := by
  unfold omegaHaarCompletion_commutator omegaHaarAngleTransverse
  rw [h.1,omegaHaarAngleMode_product p a d l U h]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_difference_right]
  exact (LocalStar.neg_sub_eq _ _).symm

theorem omegaHaarAngleTransverse_commutator (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_commutator p a d (omegaHaarAngleTransverse p d l U) =
      omegaHaarCompletion_scale p ((𝟙 + -l)*l) U := by
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarAngleTransverse_projector p d l U,omegaHaarCompletion_reminimize_scale,
    omegaHaarAngleMode_product p a d l U h,omegaHaarAngleTransverse_projector_zero p a d l U h,
    omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_mul]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem omegaHaarAngleMode_commutator_square (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d U) =
      omegaHaarCompletion_scale p (-((𝟙 + -l)*l)) U := by
  rw [omegaHaarAngleMode_commutator p a d l U h]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarSkewOperator_pair_right p _ (omegaHaarSkewOperator_commutator p a d),
    omegaHaarCompletion_pair_neg_right,neg_neg]
  rw [omegaHaarCompletion_commutator_skew p a d C (omegaHaarAngleTransverse p d l U),
    omegaHaarAngleTransverse_commutator p a d l U h,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_mul]

end Rootless
end LocalStar
