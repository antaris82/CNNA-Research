import Rootless_Global.G580GlobalMixedReflection
import Rootless_Global.G567HaarSkewOperatorBracket

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r161TwistedPair (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) : TreeR QStar :=
  omegaHaarCompletion_pair p A (omegaHaarCompletion_reflection p a B)

def r161Mixed (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_commutator p a d (omegaHaarCompletion_reflection p a A)

theorem r161TwistedPair_comm (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) : r161TwistedPair p a A B = r161TwistedPair p a B A := by
  unfold r161TwistedPair
  rw [← omegaHaarCompletion_reflection_selfAdjoint p a A B,
    omegaHaarCompletion_pair_comm p (omegaHaarCompletion_reflection p a A) B]

theorem r161TwistedPair_add_right (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B C : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a A (omegaHaarCompletion_add p B C) =
      r161TwistedPair p a A B + r161TwistedPair p a A C := by
  unfold r161TwistedPair
  rw [← omegaHaarCompletion_reflection_selfAdjoint p a A (omegaHaarCompletion_add p B C),
    omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_reflection_selfAdjoint p a A B,
    omegaHaarCompletion_reflection_selfAdjoint p a A C]

theorem r161TwistedPair_scale_right (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    r161TwistedPair p a A (omegaHaarCompletion_scale p r B) = r * r161TwistedPair p a A B := by
  unfold r161TwistedPair
  rw [← omegaHaarCompletion_reflection_selfAdjoint p a A (omegaHaarCompletion_scale p r B),
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_reflection_selfAdjoint p a A B]

theorem r161TwistedPair_nondegenerate (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (h : ∀ B, r161TwistedPair p a B A = 𝟘) :
    A = omegaHaarCompletion_zero p := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  calc
    omegaHaarCompletion_pair p C A = omegaHaarCompletion_pair p
        (omegaHaarCompletion_reflection p a C) (omegaHaarCompletion_reflection p a A) :=
      (omegaHaarCompletion_reflection_pair p a C A).symm
    _ = 𝟘 := h (omegaHaarCompletion_reflection p a C)
    _ = _ := (omegaHaarCompletion_pair_zero_right p C).symm

theorem r161TwistedPair_image (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (h : omegaHaarCompletion_reminimize p a A = A) :
    r161TwistedPair p a A A = omegaHaarCompletion_energy p A := by
  unfold r161TwistedPair
  rw [omegaHaarCompletion_pair_reflection_right, h, omegaRealTwo_mul_eq_add,
    add_assoc, add_neg_cancel, add_zero, omegaHaarCompletion_pair_self]

theorem r161TwistedPair_kernel (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (h : omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_zero p) :
    r161TwistedPair p a A A = -omegaHaarCompletion_energy p A := by
  unfold r161TwistedPair
  rw [omegaHaarCompletion_pair_reflection_right, h, omegaHaarCompletion_pair_zero_right,
    mul_zero, zero_add, omegaHaarCompletion_pair_self]

theorem r161TwistedPair_commutator_selfAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a (omegaHaarCompletion_commutator p a d A) B =
      r161TwistedPair p a A (omegaHaarCompletion_commutator p a d B) := by
  unfold r161TwistedPair
  rw [omegaHaarCompletion_commutator_skew p a d A (omegaHaarCompletion_reflection p a B),
    r160Global_comm_reflection_anticomm p a d B, omegaHaarCompletion_pair_neg_right, neg_neg]

theorem r161Mixed_twistedSkew (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a (r161Mixed p a d A) B = -r161TwistedPair p a A (r161Mixed p a d B) := by
  unfold r161TwistedPair r161Mixed
  rw [r160Global_mixed_selfAdjoint p a d A (omegaHaarCompletion_reflection p a B),
    omegaHaarCompletion_reflection_involution]
  rw [← omegaHaarCompletion_pair_neg_right]
  have h := r160Global_comm_reflection_anticomm p a d (omegaHaarCompletion_reflection p a B)
  rw [omegaHaarCompletion_reflection_involution] at h
  exact congrArg (omegaHaarCompletion_pair p A) h

theorem r161Reflection_commutator_conj (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reflection p a (omegaHaarCompletion_commutator p a d (omegaHaarCompletion_reflection p a A)) =
      omegaHaarCompletion_neg p (omegaHaarCompletion_commutator p a d A) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have h := r160Global_comm_reflection_anticomm p a d (omegaHaarCompletion_reflection p a A)
  rw [omegaHaarCompletion_reflection_involution] at h
  have hp := congrArg (omegaHaarCompletion_pair p C) h
  rw [omegaHaarCompletion_pair_neg_right] at hp
  have hn := congrArg (fun x : TreeR QStar => -x) hp
  rw [neg_neg] at hn
  rw [omegaHaarCompletion_pair_neg_right]
  exact hn.symm

theorem r161Commutator_neg (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_commutator p a d (omegaHaarCompletion_neg p A) =
      omegaHaarCompletion_neg p (omegaHaarCompletion_commutator p a d A) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarSkewOperator_pair_right p _ (omegaHaarSkewOperator_commutator p a d) C (omegaHaarCompletion_neg p A),
    omegaHaarCompletion_pair_neg_right, neg_neg, omegaHaarCompletion_pair_neg_right]
  exact omegaHaarCompletion_commutator_skew p a d C A

theorem r161Mixed_square (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    r161Mixed p a d (r161Mixed p a d A) = omegaHaarCompletion_neg p
      (omegaHaarCompletion_commutator p a d (omegaHaarCompletion_commutator p a d A)) := by
  unfold r161Mixed
  rw [r161Reflection_commutator_conj, r161Commutator_neg]

theorem r161Mixed_square_pair (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p A (r161Mixed p a d (r161Mixed p a d A)) =
      omegaHaarCompletion_energy p (omegaHaarCompletion_commutator p a d A) := by
  rw [r161Mixed_square, omegaHaarCompletion_pair_neg_right]
  exact (omegaHaarCompletion_commutator_square_energy p a d A).symm

end Rootless
end LocalStar
