import Rootless_Global.G581HaarReflectionTwistedPair

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r162TwistedPair_diagonal_decompose (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a A A =
      omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a A) +
        -omegaHaarCompletion_energy p (omegaHaarCompletion_residual p a A) := by
  have hp := omegaHaarCompletion_reminimize_selfAdjoint p a A (omegaHaarCompletion_reminimize p a A)
  rw [omegaHaarCompletion_reminimize_idem] at hp
  unfold r161TwistedPair
  rw [omegaHaarCompletion_pair_reflection_right,← hp,omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_reminimize_pythagoras p a A,
    omegaRealTwo_mul_eq_add,neg_add,← add_assoc]
  rw [add_assoc (omegaHaarCompletion_energy p (omegaHaarCompletion_reminimize p a A)),
    add_neg_cancel,add_zero]

theorem r162TwistedPair_ext (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ C, r161TwistedPair p a C A = r161TwistedPair p a C B) : A = B := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have he := h (omegaHaarCompletion_reflection p a C)
  unfold r161TwistedPair at he
  rw [omegaHaarCompletion_reflection_pair,omegaHaarCompletion_reflection_pair] at he
  exact he

theorem r162TwistedPair_neg_right (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a A (omegaHaarCompletion_neg p B) = -r161TwistedPair p a A B := by
  unfold r161TwistedPair
  rw [← omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_reflection_selfAdjoint]

theorem r162TwistedPair_difference_right (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B C : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a A (omegaHaarCompletion_difference p B C) =
      r161TwistedPair p a A B + -r161TwistedPair p a A C := by
  unfold omegaHaarCompletion_difference
  rw [r161TwistedPair_add_right,r162TwistedPair_neg_right]

theorem r162TwistedPair_difference_left (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B C : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a (omegaHaarCompletion_difference p A B) C =
      r161TwistedPair p a A C + -r161TwistedPair p a B C := by
  rw [r161TwistedPair_comm p a (omegaHaarCompletion_difference p A B) C,
    r162TwistedPair_difference_right,r161TwistedPair_comm p a C A,r161TwistedPair_comm p a C B]

def R162TwistedSkew (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∀ A B, r161TwistedPair p a (F A) B = -r161TwistedPair p a A (F B)

theorem r162TwistedSkew_pair_right (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : R162TwistedSkew p a F) (A B : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a A (F B) = -r161TwistedPair p a (F A) B := by
  rw [r161TwistedPair_comm p a A (F B),h B A,r161TwistedPair_comm p a B (F A)]

theorem r162TwistedSkew_additive (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : R162TwistedSkew p a F) (A B : OmegaHaarNamedEnergyCompletion p) :
    F (omegaHaarCompletion_add p A B) = omegaHaarCompletion_add p (F A) (F B) := by
  apply r162TwistedPair_ext p a
  intro C
  rw [r162TwistedSkew_pair_right p a F h C (omegaHaarCompletion_add p A B),
    r161TwistedPair_add_right,neg_add,r161TwistedPair_add_right,
    r162TwistedSkew_pair_right p a F h C A,r162TwistedSkew_pair_right p a F h C B]

theorem r162TwistedSkew_scale (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : R162TwistedSkew p a F) (A : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    F (omegaHaarCompletion_scale p r A) = omegaHaarCompletion_scale p r (F A) := by
  apply r162TwistedPair_ext p a
  intro C
  rw [r162TwistedSkew_pair_right p a F h C (omegaHaarCompletion_scale p r A),
    r161TwistedPair_scale_right,r161TwistedPair_scale_right,
    r162TwistedSkew_pair_right p a F h C A,mul_neg]

theorem r162TwistedSkew_difference (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (h : R162TwistedSkew p a F) (A B : OmegaHaarNamedEnergyCompletion p) :
    F (omegaHaarCompletion_difference p A B) = omegaHaarCompletion_difference p (F A) (F B) := by
  apply r162TwistedPair_ext p a
  intro C
  rw [r162TwistedSkew_pair_right p a F h C (omegaHaarCompletion_difference p A B),
    r162TwistedPair_difference_right,r162TwistedPair_difference_right,
    r162TwistedSkew_pair_right p a F h C A,r162TwistedSkew_pair_right p a F h C B,neg_add]

theorem r162TwistedSkew_bracket (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F G : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hf : R162TwistedSkew p a F) (hg : R162TwistedSkew p a G) :
    R162TwistedSkew p a (omegaHaarOperatorBracket p F G) := by
  intro A B
  unfold omegaHaarOperatorBracket
  rw [r162TwistedPair_difference_left,r162TwistedPair_difference_right,
    hf (G A) B,hg A (F B),hg (F A) B,hf A (G B),neg_neg,neg_neg]
  exact (CRing.neg_sub' _ _).symm

theorem r162TwistedSkew_linearCombination (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F G : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hf : R162TwistedSkew p a F) (hg : R162TwistedSkew p a G) (r s : TreeR QStar) :
    R162TwistedSkew p a (fun A => omegaHaarCompletion_add p
      (omegaHaarCompletion_scale p r (F A)) (omegaHaarCompletion_scale p s (G A))) := by
  intro A B
  have hl : r161TwistedPair p a (omegaHaarCompletion_add p
      (omegaHaarCompletion_scale p r (F A)) (omegaHaarCompletion_scale p s (G A))) B =
      r * r161TwistedPair p a (F A) B + s * r161TwistedPair p a (G A) B := by
    rw [r161TwistedPair_comm p a _ B,r161TwistedPair_add_right,
      r161TwistedPair_scale_right,r161TwistedPair_scale_right,
      r161TwistedPair_comm p a B (F A),r161TwistedPair_comm p a B (G A)]
  rw [hl,r161TwistedPair_add_right,r161TwistedPair_scale_right,
    r161TwistedPair_scale_right,hf A B,hg A B,mul_neg,mul_neg,neg_add]

theorem r162TwistedBracket_nested_pair (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F G H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hf : R162TwistedSkew p a F) (C A : OmegaHaarNamedEnergyCompletion p) :
    r161TwistedPair p a C (omegaHaarOperatorBracket p F (omegaHaarOperatorBracket p G H) A) =
      (r161TwistedPair p a C (F (G (H A))) + -r161TwistedPair p a C (F (H (G A)))) +
        -(r161TwistedPair p a C (G (H (F A))) + -r161TwistedPair p a C (H (G (F A)))) := by
  unfold omegaHaarOperatorBracket
  rw [r162TwistedSkew_difference p a F hf,r162TwistedPair_difference_right,
    r162TwistedPair_difference_right,r162TwistedPair_difference_right]

theorem r162TwistedBracket_jacobi (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F G H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hf : R162TwistedSkew p a F) (hg : R162TwistedSkew p a G) (hh : R162TwistedSkew p a H)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_add p
      (omegaHaarCompletion_add p (omegaHaarOperatorBracket p F (omegaHaarOperatorBracket p G H) A)
        (omegaHaarOperatorBracket p G (omegaHaarOperatorBracket p H F) A))
      (omegaHaarOperatorBracket p H (omegaHaarOperatorBracket p F G) A) = omegaHaarCompletion_zero p := by
  apply r162TwistedPair_ext p a
  intro C
  rw [r161TwistedPair_add_right,r161TwistedPair_add_right,
    r162TwistedBracket_nested_pair p a F G H hf C A,
    r162TwistedBracket_nested_pair p a G H F hg C A,
    r162TwistedBracket_nested_pair p a H F G hh C A]
  have hz : r161TwistedPair p a C (omegaHaarCompletion_zero p) = 𝟘 := by
    unfold r161TwistedPair
    rw [← omegaHaarCompletion_reflection_selfAdjoint,omegaHaarCompletion_pair_zero_right]
  rw [hz]
  exact omegaHaarScalar_jacobi _ _ _ _ _ _

theorem r162TwistedSkew_mixed (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    R162TwistedSkew p a (r161Mixed p a d) := r161Mixed_twistedSkew p a d

theorem r162TwistedSkew_mixed_bracket (p : OmegaNode TreeN.zero) (a d e : OmegaHaarAnchorIndex) :
    R162TwistedSkew p a (omegaHaarOperatorBracket p (r161Mixed p a d) (r161Mixed p a e)) :=
  r162TwistedSkew_bracket p a _ _ (r162TwistedSkew_mixed p a d) (r162TwistedSkew_mixed p a e)

end Rootless
end LocalStar
