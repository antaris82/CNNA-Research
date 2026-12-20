import Phase3_0229.CL227RetainedClock

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.DoubleDark
open JoinedStar JoinedMean SharedTicks MeanResponse StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "I" => Child (r248Arity o)
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Z" => omegaHaarCompletion_zero

theorem signs (p : N) (i : I) (x : H p) (h : keep p i x = Z p) :
    first p x = omegaHaarCompletion_neg p (childMirror p o k x) ∧ second p i x = childMirror p o k x := by
  let B := omegaHaarCompletion_pair p
  let T := first p
  let S := second p i
  let E := E0 p
  have hn (z : H p) : B z (T x) = -B z (S x) := by
    have hu := congrArg (omegaHaarCompletion_pair p z) h
    unfold keep MeanProjection.M mean weighted at hu
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,← left_distrib,omegaHaarCompletion_pair_zero_right] at hu
    have hv := TreeR.mul_left_cancel_of_ne half_ne (hu.trans (mul_zero _).symm)
    exact add_right_cancel (hv.trans (neg_add_cancel _).symm)
  have he : E (omegaHaarCompletion_difference p (T x) x) =
      omegaHaarCompletion_difference p (T x) x :=
    (StarSupport.support p o k (TreeN.zero_lt_succ _) StarSampling.binary_triple (first_static p) x).2
  have hf (u v : H p) : B (E u) v = B u (E v) := star_pair p o k u v
  have hs : E (S x) = E x := shared_static p i x
  have ht (z : H p) : B z (T x) = -B z (childMirror p o k x) := by
    have hu := congrArg (B z) he
    rw [← hf] at hu
    change omegaHaarCompletion_pair p (E z) _ = omegaHaarCompletion_pair p z _ at hu
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right] at hu
    change B (E z) (T x) + -B (E z) x = B z (T x) + -B z x at hu
    rw [hn (E z),hf,hf,hs] at hu
    have hc : B z (childMirror p o k x) = omegaRealTwo * B z (E x) + -B z x := child_read p o k z x
    rw [hc,omegaRealTwo_mul_eq_add,neg_add,neg_neg,neg_add,hu,add_assoc,neg_add_cancel,add_zero]
  constructor
  · apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_neg_right]
    exact ht z
  · apply omegaHaarCompletion_pair_ext p
    intro z
    have hh := congrArg Neg.neg ((hn z).symm.trans (ht z))
    rw [neg_neg,neg_neg] at hh
    exact hh

theorem upper (p : N) (i : I) (x : H p)
    (h : keep p i x = Z p) (g : keep p i (W0 p x) = Z p) :
    W0 p x = first p x := by
  have hr : W0 p (childMirror p o k (W0 p x)) = childMirror p o k x := by
    let a := r249Base p o
    change omegaHaarCompletion_reflection p a
      (childMirror p o k (childMirror p o k (omegaHaarCompletion_reflection p a (childMirror p o k x)))) = childMirror p o k x
    rw [StarBound.mirror_twice,omegaHaarCompletion_reflection_involution]
  have hw : first p (W0 p (W0 p x)) = first p x := by
    change W0 p (first p (W0 p x)) = first p x
    rw [(signs p i _ g).1]
    have hn (u : H p) : W0 p (omegaHaarCompletion_neg p u) =
        omegaHaarCompletion_neg p (W0 p u) := turn_neg p o k u
    rw [hn,hr,(signs p i x h).1]
  have hu := congrArg (first p) hw
  rw [first_square,first_square] at hu
  exact congrArg (W0 p) hu.symm

theorem lower (p : N) (i : I) (x : H p)
    (h : keep p i x = Z p) (g : keep p i (W1 p i x) = Z p) :
    W1 p i x = second p i x := by
  have hw : second p i (W1 p i (W1 p i x)) = second p i x := by
    change W1 p i (second p i (W1 p i x)) = second p i x
    rw [(signs p i _ g).2, RetainedClock.shared_reverse, (signs p i x h).2]
  have hu := congrArg (second p i) hw
  rw [second_square,second_square] at hu
  exact congrArg (W1 p i) hu.symm

end LocalStar.Rootless.DoubleDark
