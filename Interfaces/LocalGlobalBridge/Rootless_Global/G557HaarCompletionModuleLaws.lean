import Rootless_Global.G556HaarCompletionProjectionGeometry

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarCompletion_zero (p : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_includeNamed p (omegaHaarFiniteNamedStage ⟨p,TreeN.zero⟩ FinPot.zero
    (omegaHaarFiniteBalanced_zero (TreeN.succ (TreeN.succ TreeN.zero))))

theorem omegaHaarCompletion_zero_pinned (p : OmegaNode TreeN.zero) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_zero p) = omegaPinnedRealZero p := by
  unfold omegaHaarCompletion_zero
  rw [omegaHaarCompletion_includeNamed_pinned]
  let a : OmegaHaarAnchorIndex := ⟨p,TreeN.zero⟩
  let x := omegaHaarFiniteNamedStage a FinPot.zero (omegaHaarFiniteBalanced_zero (TreeN.succ (TreeN.succ TreeN.zero)))
  have he : omegaHaarStagePotential a.root a.b x.stage = fun _ => 𝟘 := by
    change omegaHaarRealLift TreeN.zero p (natCast_pos (TreeN.zero_lt_succ (TreeN.succ TreeN.zero)))
      (le_of_lt (omegaHaarBranching_sub_one_pos TreeN.zero)) TreeZ.zeroZ (TreeN.succ TreeN.zero)
      (TreeN.succ_ne_zero TreeN.zero) (Energy.embed _ FinPot.zero) = _
    rw [omegaHaarRealLift_finite TreeN.zero p _ _ _ _ _ FinPot.zero (omegaHaarFiniteBalanced_zero _),omegaHaarFiniteLift_zero]
    funext v
    exact TreeR.ofQ_zero
  apply omegaPinnedReal_ext
  intro v
  change omegaHaarStagePotential a.root a.b x.stage v + -omegaHaarStagePotential a.root a.b x.stage p = 𝟘
  rw [he]
  exact add_neg_cancel _

theorem omegaHaarCompletion_add_comm (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p A B = omegaHaarCompletion_add p B A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_add_pinned,omegaHaarCompletion_add_pinned]
  apply omegaPinnedReal_ext
  intro v
  exact add_comm _ _

theorem omegaHaarCompletion_add_assoc (p : OmegaNode TreeN.zero) (A B C : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p (omegaHaarCompletion_add p A B) C = omegaHaarCompletion_add p A (omegaHaarCompletion_add p B C) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_add_pinned,omegaHaarCompletion_add_pinned,omegaHaarCompletion_add_pinned,omegaHaarCompletion_add_pinned]
  apply omegaPinnedReal_ext
  intro v
  exact add_assoc _ _ _

theorem omegaHaarCompletion_add_zero (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p A (omegaHaarCompletion_zero p) = A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_add_pinned,omegaHaarCompletion_zero_pinned]
  apply omegaPinnedReal_ext
  intro v
  exact add_zero _

theorem omegaHaarCompletion_zero_add (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p (omegaHaarCompletion_zero p) A = A := by
  rw [omegaHaarCompletion_add_comm,omegaHaarCompletion_add_zero]

theorem omegaHaarCompletion_add_neg_cancel (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p A (omegaHaarCompletion_neg p A) = omegaHaarCompletion_zero p := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_add_pinned,omegaHaarCompletion_neg_pinned,omegaHaarCompletion_zero_pinned]
  apply omegaPinnedReal_ext
  intro v
  exact add_neg_cancel _

theorem omegaHaarCompletion_scale_zero (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_scale p 𝟘 A = omegaHaarCompletion_zero p := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_scale_pinned,omegaHaarCompletion_zero_pinned]
  apply omegaPinnedReal_ext
  exact omegaPinnedRealScale_zero_potential _

theorem omegaHaarCompletion_scale_zeroVector (p : OmegaNode TreeN.zero) (r : TreeR QStar) :
    omegaHaarCompletion_scale p r (omegaHaarCompletion_zero p) = omegaHaarCompletion_zero p := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_scale_pinned,omegaHaarCompletion_zero_pinned]
  apply omegaPinnedReal_ext
  intro v
  exact mul_zero _

theorem omegaHaarCompletion_pair_definite (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A A = 𝟘 ↔ A = omegaHaarCompletion_zero p := by
  rw [omegaHaarCompletion_pair_self_zero,← omegaHaarCompletion_zero_pinned p]
  constructor
  · exact fun h => omegaHaarNamedEnergyCompletion_pinned_injective p h
  · exact congrArg (omegaHaarNamedEnergyCompletion_pinned p)

end Rootless
end LocalStar
