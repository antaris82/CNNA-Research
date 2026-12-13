import Rootless_Global.G563HaarSectorReflection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarCompletion_responseStep (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_reflection p a (omegaHaarCompletion_reflection p d A)

theorem omegaHaarCompletion_responseStep_inverse (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseStep p d a (omegaHaarCompletion_responseStep p a d A) = A := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_involution p a,omegaHaarCompletion_reflection_involution p d]

theorem omegaHaarCompletion_responseStep_pair (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_responseStep p a d A) (omegaHaarCompletion_responseStep p a d B) =
      omegaHaarCompletion_pair p A B := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_pair p a,omegaHaarCompletion_reflection_pair p d]

theorem omegaHaarCompletion_responseStep_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_responseStep p a d A) = omegaHaarCompletion_energy p A := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_energy p a,omegaHaarCompletion_reflection_energy p d]

theorem omegaHaarCompletion_responseStep_reverseAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_responseStep p a d A) B =
      omegaHaarCompletion_pair p A (omegaHaarCompletion_responseStep p d a B) := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_selfAdjoint p a,omegaHaarCompletion_reflection_selfAdjoint p d]

theorem omegaHaarResponseStep_scalar_expand (x u v w : TreeR QStar) :
    omegaRealTwo * (omegaRealTwo*x + -u) + -(omegaRealTwo*v + -w) =
      (omegaRealTwo*omegaRealTwo)*x + (-(omegaRealTwo*u) + (-(omegaRealTwo*v) + w)) := by
  rw [left_distrib,mul_neg,← mul_assoc,neg_add,neg_neg,add_assoc]

theorem omegaHaarCompletion_responseStep_pair_expand (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (C A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p C (omegaHaarCompletion_responseStep p a d A) =
      (omegaRealTwo*omegaRealTwo)*omegaHaarCompletion_pair p C
        (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A)) +
      (-(omegaRealTwo*omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a A)) +
        (-(omegaRealTwo*omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d A)) +
          omegaHaarCompletion_pair p C A)) := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_pair_reflection_right p a C,
    ← omegaHaarCompletion_reminimize_selfAdjoint p a C,
    omegaHaarCompletion_pair_reflection_right p d (omegaHaarCompletion_reminimize p a C),
    omegaHaarCompletion_pair_reflection_right p d C,
    omegaHaarCompletion_reminimize_selfAdjoint p a C (omegaHaarCompletion_reminimize p d A),
    omegaHaarCompletion_reminimize_selfAdjoint p a C A]
  exact omegaHaarResponseStep_scalar_expand _ _ _ _

theorem omegaHaarResponseStep_scalar_difference (x y u v w : TreeR QStar) :
    ((omegaRealTwo*omegaRealTwo)*x + (u + (v+w))) +
      -((omegaRealTwo*omegaRealTwo)*y + (v + (u+w))) =
      (omegaRealTwo*omegaRealTwo)*(x + -y) := by
  rw [add_left_comm v u w,add_sub_add_right,left_distrib,mul_neg]

theorem omegaHaarCompletion_responseStep_antisym (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_difference p (omegaHaarCompletion_responseStep p a d A)
      (omegaHaarCompletion_responseStep p d a A) =
      omegaHaarCompletion_scale p (omegaRealTwo*omegaRealTwo) (omegaHaarCompletion_commutator p a d A) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_responseStep_pair_expand p a d C A,
    omegaHaarCompletion_responseStep_pair_expand p d a C A,omegaHaarCompletion_pair_scale_right]
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_pair_difference_right]
  exact omegaHaarResponseStep_scalar_difference _ _ _ _ _

theorem omegaHaarCompletion_scale_four_zero_iff (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_scale p (omegaRealTwo*omegaRealTwo) A = omegaHaarCompletion_zero p ↔
      A = omegaHaarCompletion_zero p := by
  constructor
  · intro h
    apply (omegaHaarCompletion_pair_definite p A).mp
    have he := congrArg (omegaHaarCompletion_pair p A) h
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_assoc] at he
    have hf := congrArg (fun t : TreeR QStar => TreeR.ofQ omegaHalfQ * t) he
    rw [omegaRealHalf_two_mul,mul_zero] at hf
    have hg := congrArg (fun t : TreeR QStar => TreeR.ofQ omegaHalfQ * t) hf
    rw [omegaRealHalf_two_mul,mul_zero] at hg
    exact hg
  · intro h
    rw [h,omegaHaarCompletion_scale_zeroVector]

theorem omegaHaarCompletion_responseStep_reverse_eq_iff (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseStep p a d A = omegaHaarCompletion_responseStep p d a A ↔
      omegaHaarCompletion_commutator p a d A = omegaHaarCompletion_zero p := by
  rw [← omegaHaarCompletion_difference_zero_iff p (omegaHaarCompletion_responseStep p a d A)
    (omegaHaarCompletion_responseStep p d a A),omegaHaarCompletion_responseStep_antisym,
    omegaHaarCompletion_scale_four_zero_iff]

theorem omegaHaarCompletion_responseStep_nested_reverse_eq (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseStep p a d A = omegaHaarCompletion_responseStep p d a A :=
  (omegaHaarCompletion_responseStep_reverse_eq_iff p a d A).mpr (omegaHaarCompletion_commutator_nested_zero p a d h A)

theorem omegaHaarCompletion_responseStep_ne_self_of_commutator (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (h : omegaHaarCompletion_commutator p a d A ≠ omegaHaarCompletion_zero p) :
    omegaHaarCompletion_responseStep p a d A ≠ A := by
  intro he
  have hi := omegaHaarCompletion_responseStep_inverse p a d A
  rw [he] at hi
  apply h
  exact (omegaHaarCompletion_responseStep_reverse_eq_iff p a d A).mp (he.trans hi.symm)

end Rootless
end LocalStar
