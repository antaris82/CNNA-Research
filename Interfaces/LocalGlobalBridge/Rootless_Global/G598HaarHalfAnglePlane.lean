import Rootless_Global.G596MarkedShellProjector
import Rootless_Global.G572HaarSpectralCliffordPlane

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

abbrev R165Endo (p : OmegaNode TreeN.zero) :=
  OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p

def R165SelfAdjoint (p : OmegaNode TreeN.zero) (P : R165Endo p) : Prop :=
  ∀ U V, omegaHaarCompletion_pair p (P U) V = omegaHaarCompletion_pair p U (P V)

theorem r165SelfAdjoint_scale (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (h : R165SelfAdjoint p P) (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    P (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (P U) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← h C _,omegaHaarCompletion_pair_scale_right,h C U,omegaHaarCompletion_pair_scale_right]

theorem r165SelfAdjoint_difference (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (h : R165SelfAdjoint p P) (U V : OmegaHaarNamedEnergyCompletion p) :
    P (omegaHaarCompletion_difference p U V) = omegaHaarCompletion_difference p (P U) (P V) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← h C _,omegaHaarCompletion_pair_difference_right,h C U,h C V,omegaHaarCompletion_pair_difference_right]

theorem r165Half_add : (TreeR.ofQ (eps (K := QStar) TreeN.one)) + TreeR.ofQ (eps (K := QStar) TreeN.one) = 𝟙 := by
  rw [← TreeR.ofQ_add,show eps (K := QStar) TreeN.one + eps TreeN.one = eps TreeN.zero from eps_succ_add TreeN.zero,eps_zero,TreeR.ofQ_one]

theorem r165Two_half : omegaRealTwo * TreeR.ofQ (eps (K := QStar) TreeN.one) = 𝟙 := by
  rw [omegaRealTwo_mul_eq_add,r165Half_add]

theorem r165Half_two : TreeR.ofQ (eps (K := QStar) TreeN.one) * omegaRealTwo = 𝟙 := by
  rw [mul_comm,r165Two_half]

def r165ProjectorReflection (p : OmegaNode TreeN.zero) (P : R165Endo p) (U : OmegaHaarNamedEnergyCompletion p) :=
  omegaHaarCompletion_difference p (omegaHaarCompletion_scale p omegaRealTwo (P U)) U

def r165ProjectorComplex (p : OmegaNode TreeN.zero) (P Q : R165Endo p) (U : OmegaHaarNamedEnergyCompletion p) :=
  omegaHaarCompletion_scale p omegaRealTwo (omegaHaarOperatorBracket p P Q U)

theorem r165ProjectorComplex_skew (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (hq : R165SelfAdjoint p Q) :
    OmegaHaarSkewOperator p (r165ProjectorComplex p P Q) := by
  intro U V
  unfold r165ProjectorComplex omegaHaarOperatorBracket
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    hp (Q U) V,hq U (P V),hq (P U) V,hp U (Q V),← mul_neg,LocalStar.neg_sub_eq]

theorem r165HalfMode_complex (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (U : OmegaHaarNamedEnergyCompletion p) (hu : P U = U)
    (ha : P (Q U) = omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U) :
    r165ProjectorComplex p P Q U = omegaHaarCompletion_difference p U (omegaHaarCompletion_scale p omegaRealTwo (Q U)) := by
  unfold r165ProjectorComplex omegaHaarOperatorBracket
  rw [hu,ha]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,left_distrib,← mul_assoc,r165Two_half,one_mul,mul_neg,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem r165HalfMode_P_complex (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (U : OmegaHaarNamedEnergyCompletion p) (hu : P U = U)
    (ha : P (Q U) = omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U) :
    P (r165ProjectorComplex p P Q U) = omegaHaarCompletion_zero p := by
  rw [r165HalfMode_complex p P Q U hu ha,r165SelfAdjoint_difference p P hp,
    r165SelfAdjoint_scale p P hp,hu,ha,omegaHaarCompletion_scale_mul,r165Two_half,omegaHaarCompletion_scale_one]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem r165HalfMode_Q_complex (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hq : R165SelfAdjoint p Q) (U : OmegaHaarNamedEnergyCompletion p) (hu : P U = U)
    (ha : P (Q U) = omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U)
    (hi : Q (Q U) = Q U) : Q (r165ProjectorComplex p P Q U) = omegaHaarCompletion_neg p (Q U) := by
  rw [r165HalfMode_complex p P Q U hu ha,r165SelfAdjoint_difference p Q hq,
    r165SelfAdjoint_scale p Q hq,hi]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaRealTwo_mul_eq_add,neg_add,← add_assoc,add_neg_cancel,zero_add,omegaHaarCompletion_pair_neg_right]

theorem r165SelfAdjoint_zero (p : OmegaNode TreeN.zero) (P : R165Endo p) (h : R165SelfAdjoint p P) :
    P (omegaHaarCompletion_zero p) = omegaHaarCompletion_zero p := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← h C _,omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]

theorem r165SelfAdjoint_neg (p : OmegaNode TreeN.zero) (P : R165Endo p) (h : R165SelfAdjoint p P)
    (U : OmegaHaarNamedEnergyCompletion p) : P (omegaHaarCompletion_neg p U) = omegaHaarCompletion_neg p (P U) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← h C _,omegaHaarCompletion_pair_neg_right,h C U,omegaHaarCompletion_pair_neg_right]

theorem r165HalfMode_complex_square (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (hq : R165SelfAdjoint p Q)
    (U : OmegaHaarNamedEnergyCompletion p) (hu : P U = U)
    (ha : P (Q U) = omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U)
    (hi : Q (Q U) = Q U) :
    r165ProjectorComplex p P Q (r165ProjectorComplex p P Q U) = omegaHaarCompletion_neg p U := by
  change omegaHaarCompletion_scale p omegaRealTwo (omegaHaarCompletion_difference p
    (P (Q (r165ProjectorComplex p P Q U))) (Q (P (r165ProjectorComplex p P Q U)))) = _
  rw [r165HalfMode_P_complex p P Q hp U hu ha,r165SelfAdjoint_zero p Q hq,
    r165HalfMode_Q_complex p P Q hq U hu ha hi,r165SelfAdjoint_neg p P hp,ha]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_zero_right,neg_zero,add_zero,mul_neg,← mul_assoc,r165Two_half,one_mul,
    omegaHaarCompletion_pair_neg_right]

theorem r165HalfMode_complex_pair (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (hq : R165SelfAdjoint p Q)
    (U : OmegaHaarNamedEnergyCompletion p) (hu : P U = U)
    (ha : P (Q U) = omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U)
    (hi : Q (Q U) = Q U) :
    omegaHaarCompletion_pair p (r165ProjectorComplex p P Q U) (r165ProjectorComplex p P Q U) =
      omegaHaarCompletion_pair p U U := by
  rw [r165ProjectorComplex_skew p P Q hp hq U (r165ProjectorComplex p P Q U),
    r165HalfMode_complex_square p P Q hp hq U hu ha hi,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem r165HalfMode_orthogonal (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (hq : R165SelfAdjoint p Q) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p U (r165ProjectorComplex p P Q U) = 𝟘 := by
  unfold r165ProjectorComplex omegaHaarOperatorBracket
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    ← hp U (Q U),← hq U (P U),omegaHaarCompletion_pair_comm p (P U) (Q U),add_neg_cancel,mul_zero]

def r165HalfPlane (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (U : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) :=
  omegaHaarCompletion_add p (omegaHaarCompletion_scale p x U)
    (omegaHaarCompletion_scale p y (r165ProjectorComplex p P Q U))

theorem r165HalfPlane_complex (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (hq : R165SelfAdjoint p Q)
    (U : OmegaHaarNamedEnergyCompletion p) (hu : P U = U)
    (ha : P (Q U) = omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U)
    (hi : Q (Q U) = Q U) (x y : TreeR QStar) :
    r165ProjectorComplex p P Q (r165HalfPlane p P Q U x y) = r165HalfPlane p P Q U (-y) x := by
  unfold r165HalfPlane
  rw [omegaHaarSkewOperator_add p _ (r165ProjectorComplex_skew p P Q hp hq),
    omegaHaarSkewOperator_scale p _ (r165ProjectorComplex_skew p P Q hp hq),
    omegaHaarSkewOperator_scale p _ (r165ProjectorComplex_skew p P Q hp hq),
    r165HalfMode_complex_square p P Q hp hq U hu ha hi]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,mul_neg,neg_mul,add_comm]

theorem r165HalfPlane_neg (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (U : OmegaHaarNamedEnergyCompletion p) (x y : TreeR QStar) :
    omegaHaarCompletion_neg p (r165HalfPlane p P Q U x y) = r165HalfPlane p P Q U (-x) (-y) := by
  unfold r165HalfPlane
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,neg_add,neg_mul,neg_mul]

theorem r165HalfPlane_reflection (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (U : OmegaHaarNamedEnergyCompletion p) (hu : P U = U)
    (ha : P (Q U) = omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U)
    (x y : TreeR QStar) :
    r165ProjectorReflection p P (r165HalfPlane p P Q U x y) = r165HalfPlane p P Q U x (-y) := by
  unfold r165ProjectorReflection r165HalfPlane
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,← hp C _,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    hp C U,hp C (r165ProjectorComplex p P Q U),hu,r165HalfMode_P_complex p P Q hp U hu ha,
    omegaHaarCompletion_pair_zero_right,mul_zero,add_zero,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaRealTwo_mul_eq_add,neg_add,← add_assoc,add_assoc (x * omegaHaarCompletion_pair p C U) _ _,add_neg_cancel,add_zero,neg_mul]

theorem r165HalfPlane_coordinates_injective (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (hq : R165SelfAdjoint p Q)
    (U : OmegaHaarNamedEnergyCompletion p) (hu : P U = U)
    (ha : P (Q U) = omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U)
    (hi : Q (Q U) = Q U) (hne : U ≠ omegaHaarCompletion_zero p)
    (x y x' y' : TreeR QStar) (he : r165HalfPlane p P Q U x y = r165HalfPlane p P Q U x' y') : x = x' ∧ y = y' := by
  have hb : omegaHaarCompletion_pair p U U ≠ 𝟘 := fun hz => hne ((omegaHaarCompletion_pair_definite p U).mp hz)
  have hx := congrArg (omegaHaarCompletion_pair p U) he
  have hy := congrArg (omegaHaarCompletion_pair p (r165ProjectorComplex p P Q U)) he
  dsimp only [r165HalfPlane] at hx hy
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    r165HalfMode_orthogonal p P Q hp hq,mul_zero,mul_zero,add_zero,add_zero,
    mul_comm x (omegaHaarCompletion_pair p U U),mul_comm x' (omegaHaarCompletion_pair p U U)] at hx
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p (r165ProjectorComplex p P Q U) U,
    r165HalfMode_orthogonal p P Q hp hq,mul_zero,mul_zero,zero_add,zero_add,
    r165HalfMode_complex_pair p P Q hp hq U hu ha hi,
    mul_comm y (omegaHaarCompletion_pair p U U),mul_comm y' (omegaHaarCompletion_pair p U U)] at hy
  exact ⟨TreeR.mul_left_cancel_of_ne hb hx,TreeR.mul_left_cancel_of_ne hb hy⟩

end Rootless
end LocalStar
