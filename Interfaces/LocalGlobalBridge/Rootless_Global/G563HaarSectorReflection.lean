import Rootless_Global.G559HaarCommutatorSkew

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarCompletion_reflection (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_difference p
    (omegaHaarCompletion_scale p omegaRealTwo (omegaHaarCompletion_reminimize p a A)) A

theorem omegaHaarCompletion_pair_reflection_right (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A (omegaHaarCompletion_reflection p a B) =
      omegaRealTwo * omegaHaarCompletion_pair p A (omegaHaarCompletion_reminimize p a B) +
        -omegaHaarCompletion_pair p A B := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem omegaHaarCompletion_reflection_selfAdjoint (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_reflection p a A) B =
      omegaHaarCompletion_pair p A (omegaHaarCompletion_reflection p a B) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right]

theorem omegaHaarCompletion_reminimize_reflection (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reflection p a A) =
      omegaHaarCompletion_reminimize p a A := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_idem]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem omegaHaarCompletion_reflection_involution (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reflection p a (omegaHaarCompletion_reflection p a A) = A := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_reflection_right p a C (omegaHaarCompletion_reflection p a A),
    omegaHaarCompletion_reminimize_reflection,omegaHaarCompletion_pair_reflection_right p a C A,
    neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem omegaHaarCompletion_reflection_pair (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_reflection p a A) (omegaHaarCompletion_reflection p a B) =
      omegaHaarCompletion_pair p A B := by
  rw [omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_reflection_involution]

theorem omegaHaarCompletion_reflection_energy (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_reflection p a A) = omegaHaarCompletion_energy p A := by
  rw [← omegaHaarCompletion_pair_self p (omegaHaarCompletion_reflection p a A),
    ← omegaHaarCompletion_pair_self p A,omegaHaarCompletion_reflection_pair]

end Rootless
end LocalStar
