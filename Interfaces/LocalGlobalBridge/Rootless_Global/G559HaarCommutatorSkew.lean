import Rootless_Global.G558HaarCompletionCommutator

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarCompletion_pair_neg_left (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_neg p A) B = -omegaHaarCompletion_pair p A B := by
  calc
    _ = omegaHaarCompletion_pair p B (omegaHaarCompletion_neg p A) := omegaHaarCompletion_pair_comm p _ _
    _ = -omegaHaarCompletion_pair p B A := omegaHaarCompletion_pair_neg_right p B A
    _ = _ := congrArg (fun t : TreeR QStar => -t) (omegaHaarCompletion_pair_comm p B A)

theorem omegaHaarCompletion_pair_difference_right (p : OmegaNode TreeN.zero) (A B C : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A (omegaHaarCompletion_difference p B C) =
      omegaHaarCompletion_pair p A B + -omegaHaarCompletion_pair p A C := by
  unfold omegaHaarCompletion_difference
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right]

theorem omegaHaarCompletion_pair_difference_left (p : OmegaNode TreeN.zero) (A B C : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_difference p A B) C =
      omegaHaarCompletion_pair p A C + -omegaHaarCompletion_pair p B C := by
  unfold omegaHaarCompletion_difference
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_neg_left]

theorem omegaHaarCompletion_pair_zero_right (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A (omegaHaarCompletion_zero p) = 𝟘 := by
  have h := omegaHaarCompletion_pair_add_right p A (omegaHaarCompletion_zero p) (omegaHaarCompletion_zero p)
  rw [omegaHaarCompletion_add_zero] at h
  exact CRing.add_left_cancel (h.symm.trans (add_zero _).symm)

theorem omegaHaarCompletion_pair_zero_left (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_zero p) A = 𝟘 :=
  (omegaHaarCompletion_pair_comm p _ _).trans (omegaHaarCompletion_pair_zero_right p A)

theorem omegaHaarCompletion_reminimize_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_zero p) = omegaHaarCompletion_zero p := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← omegaHaarCompletion_reminimize_selfAdjoint p a C (omegaHaarCompletion_zero p),
    omegaHaarCompletion_pair_zero_right p (omegaHaarCompletion_reminimize p a C),omegaHaarCompletion_pair_zero_right p C]

theorem omegaHaarCompletion_pair_projectorProduct_reverse (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A)) B =
      omegaHaarCompletion_pair p A (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a B)) := by
  rw [omegaHaarCompletion_reminimize_selfAdjoint p a (omegaHaarCompletion_reminimize p d A) B,
    omegaHaarCompletion_reminimize_selfAdjoint p d A (omegaHaarCompletion_reminimize p a B)]

theorem omegaHaarCompletion_commutator_skew (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_commutator p a d A) B =
      -omegaHaarCompletion_pair p A (omegaHaarCompletion_commutator p a d B) := by
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_projectorProduct_reverse p a d A B,
    omegaHaarCompletion_pair_projectorProduct_reverse p d a A B]
  exact (CRing.neg_sub' _ _).symm

theorem omegaHaarCompletion_commutator_diagonal_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_commutator p a d A) A = 𝟘 := by
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_projectorProduct_reverse p a d A A,
    omegaHaarCompletion_pair_comm p A (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a A)),add_neg_cancel]

theorem omegaHaarCompletion_commutator_square_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_commutator p a d A) =
      -omegaHaarCompletion_pair p A (omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d A)) := by
  rw [← omegaHaarCompletion_pair_self p (omegaHaarCompletion_commutator p a d A)]
  exact omegaHaarCompletion_commutator_skew p a d A _

theorem omegaHaarCompletion_commutator_square_zero_iff (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d A) = omegaHaarCompletion_zero p ↔
      omegaHaarCompletion_commutator p a d A = omegaHaarCompletion_zero p := by
  constructor
  · intro h
    apply (omegaHaarCompletion_pair_definite p (omegaHaarCompletion_commutator p a d A)).mp
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_commutator_square_energy,h,
      omegaHaarCompletion_pair_zero_right,neg_zero]
  · intro h
    rw [h]
    unfold omegaHaarCompletion_commutator
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mpr
    simp only [omegaHaarCompletion_reminimize_zero]

end Rootless
end LocalStar
