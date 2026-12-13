import Rootless_Global.G570HaarAngleEigenplane

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarSpectralComplex (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_scale p r (omegaHaarCompletion_commutator p a d U)

theorem omegaHaarSpectralComplex_skew (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) : OmegaHaarSkewOperator p (omegaHaarSpectralComplex p a d r) := by
  intro U V
  unfold omegaHaarSpectralComplex
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_commutator_skew,mul_neg]

theorem omegaHaarSpectralComplex_square (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) :
    omegaHaarSpectralComplex p a d r (omegaHaarSpectralComplex p a d r U) = omegaHaarCompletion_neg p U := by
  unfold omegaHaarSpectralComplex
  rw [omegaHaarSkewOperator_scale p (omegaHaarCompletion_commutator p a d)
    (omegaHaarSkewOperator_commutator p a d),omegaHaarCompletion_scale_mul,
    omegaHaarAngleMode_commutator_square p a d l U h,omegaHaarCompletion_scale_mul,mul_neg,hr]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]

theorem omegaHaarSpectralComplex_pair_isometry (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U V : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarSpectralComplex p a d r (omegaHaarSpectralComplex p a d r V) = omegaHaarCompletion_neg p V) :
    omegaHaarCompletion_pair p (omegaHaarSpectralComplex p a d r U) (omegaHaarSpectralComplex p a d r V) =
      omegaHaarCompletion_pair p U V := by
  rw [omegaHaarSpectralComplex_skew p a d r U (omegaHaarSpectralComplex p a d r V),h,
    omegaHaarCompletion_pair_neg_right,neg_neg]

theorem omegaHaarSpectralComplex_mode_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r*r)*((𝟙 + -l)*l) = 𝟙) :
    omegaHaarCompletion_energy p (omegaHaarSpectralComplex p a d r U) = omegaHaarCompletion_energy p U := by
  rw [← omegaHaarCompletion_pair_self p (omegaHaarSpectralComplex p a d r U),← omegaHaarCompletion_pair_self p U]
  exact omegaHaarSpectralComplex_pair_isometry p a d r U U (omegaHaarSpectralComplex_square p a d r l U h hr)

theorem omegaHaarSpectralComplex_mode_transverse (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_reminimize p a (omegaHaarSpectralComplex p a d r U) = omegaHaarCompletion_zero p := by
  unfold omegaHaarSpectralComplex
  rw [omegaHaarAngleMode_commutator p a d l U h,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_neg,omegaHaarAngleTransverse_projector_zero p a d l U h]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero,mul_zero]

theorem omegaHaarSpectralComplex_diagonal_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarSpectralComplex p a d r U) U = 𝟘 := by
  unfold omegaHaarSpectralComplex
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_commutator_diagonal_zero,mul_zero]

theorem omegaHaarSpectralComplex_reflection_mode (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_reflection p a (omegaHaarSpectralComplex p a d r U) =
      omegaHaarCompletion_neg p (omegaHaarSpectralComplex p a d r U) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarSpectralComplex_mode_transverse p a d r l U h,omegaHaarCompletion_scale_zeroVector]
  unfold omegaHaarCompletion_difference
  exact omegaHaarCompletion_zero_add p _

theorem omegaHaarAngleMode_reflection (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_reflection p a U = U := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_reflection_right,h.1,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

end Rootless
end LocalStar
