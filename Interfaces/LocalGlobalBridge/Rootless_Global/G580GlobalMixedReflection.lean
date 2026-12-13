import Rootless_Global.G563HaarSectorReflection
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId

theorem r160Global_anticomm_scalar_cert :
    polyCheck ((PE.var TreeN.zero + PE.var TreeN.zero) + -PE.var (TreeN.succ TreeN.zero) + -PE.var (TreeN.succ (TreeN.succ TreeN.zero)))
      (-((PE.var (TreeN.succ TreeN.zero) + -PE.var TreeN.zero) + (PE.var (TreeN.succ TreeN.zero) + -PE.var TreeN.zero) + -(PE.var (TreeN.succ TreeN.zero) + -PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel

theorem r160Global_comm_reflection_anticomm (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_reflection p a A) =
      omegaHaarCompletion_neg p (omegaHaarCompletion_reflection p a (omegaHaarCompletion_commutator p a d A)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  let x := omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a
    (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a A)))
  let y := omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A))
  let z := omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a A))
  have hL : omegaHaarCompletion_pair p C (omegaHaarCompletion_commutator p a d
      (omegaHaarCompletion_reflection p a A)) = omegaRealTwo * x + -y + -z := by
    unfold omegaHaarCompletion_commutator
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_reminimize_reflection p a]
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference p d,
      omegaHaarCompletion_reminimize_difference p a,
      omegaHaarCompletion_reminimize_scale p d,
      omegaHaarCompletion_reminimize_scale p a,
      omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_right]
  have hP : omegaHaarCompletion_pair p C (omegaHaarCompletion_reminimize p a
      (omegaHaarCompletion_commutator p a d A)) = y + -x := by
    unfold omegaHaarCompletion_commutator
    rw [omegaHaarCompletion_reminimize_difference p a,
      omegaHaarCompletion_reminimize_idem p a, omegaHaarCompletion_pair_difference_right]
  have hK : omegaHaarCompletion_pair p C (omegaHaarCompletion_commutator p a d A) = y + -z := by
    unfold omegaHaarCompletion_commutator
    rw [omegaHaarCompletion_pair_difference_right]
  rw [hL, omegaHaarCompletion_pair_neg_right, omegaHaarCompletion_pair_reflection_right, hP, hK,
    omegaRealTwo_mul_eq_add, omegaRealTwo_mul_eq_add]
  exact polyCheck_sound (lookup [x,y,z]) r160Global_anticomm_scalar_cert

theorem r160Global_mixed_selfAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_commutator p a d
      (omegaHaarCompletion_reflection p a A)) B =
    omegaHaarCompletion_pair p A (omegaHaarCompletion_commutator p a d
      (omegaHaarCompletion_reflection p a B)) := by
  rw [omegaHaarCompletion_commutator_skew p a d,
    omegaHaarCompletion_reflection_selfAdjoint p a,
    r160Global_comm_reflection_anticomm p a d B,
    omegaHaarCompletion_pair_neg_right]

theorem r160Global_sameAnchor_nested_commute (p o : OmegaNode TreeN.zero)
    (b c : TreeN) (h : TreeN.PathLE b c) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_commutator p ⟨o,b⟩ ⟨o,c⟩ A = omegaHaarCompletion_zero p :=
  omegaHaarCompletion_commutator_nested_zero p ⟨o,b⟩ ⟨o,c⟩
    ⟨h, OmegaSelectedWordReach.origin⟩ A

end Rootless
end LocalStar
