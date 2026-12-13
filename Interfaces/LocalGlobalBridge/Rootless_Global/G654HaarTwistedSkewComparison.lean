import Rootless_Global.G653HaarMarkedTwistRanks

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r176TwistedPair (p : OmegaNode TreeN.zero) (S : R165Endo p) (U V : R174Vector p) : R175Scalar :=
  omegaHaarCompletion_pair p U (S V)

def r176TwistedSkew (p : OmegaNode TreeN.zero) (S F : R165Endo p) : Prop :=
  ∀ U V, r176TwistedPair p S (F U) V= -r176TwistedPair p S U (F V)

theorem r176TwistedSkew_iff_commute (p : OmegaNode TreeN.zero) (S F : R165Endo p)
    (hF : OmegaHaarSkewOperator p F) :
    r176TwistedSkew p S F ↔ ∀ V, F (S V)=S (F V) := by
  constructor
  · intro h V
    apply omegaHaarCompletion_pair_ext p
    intro U
    have he := h U V
    unfold r176TwistedPair at he
    rw [hF U (S V)] at he
    have hh := congrArg (fun x : R175Scalar => -x) he
    rw [neg_neg,neg_neg] at hh
    exact hh
  · intro h U V
    unfold r176TwistedPair
    rw [hF U (S V),h V]

theorem r176Twist_sector_agrees (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (U V : R174Vector p) :
    r176TwistedPair p (omegaHaarCompletion_reflection p a) U V=r161TwistedPair p a U V := rfl

theorem r176Reflection_pair (p : OmegaNode TreeN.zero) (P : R165Endo p) (U V : R174Vector p) :
    r176TwistedPair p (r165ProjectorReflection p P) U V=
      omegaRealTwo*omegaHaarCompletion_pair p U (P V) + -omegaHaarCompletion_pair p U V := by
  unfold r176TwistedPair r165ProjectorReflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]

theorem r176Reflection_pair_image (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (U V : R174Vector p) (h : P V=V) :
    r176TwistedPair p (r165ProjectorReflection p P) U V=omegaHaarCompletion_pair p U V := by
  rw [r176Reflection_pair,h,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

theorem r176Reflection_pair_kernel (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (U V : R174Vector p) (h : P V=omegaHaarCompletion_zero p) :
    r176TwistedPair p (r165ProjectorReflection p P) U V= -omegaHaarCompletion_pair p U V := by
  rw [r176Reflection_pair,h,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add]

theorem r176Projector_residual_kernel (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U : R174Vector p) :
    P (omegaHaarCompletion_difference p U (P U))=omegaHaarCompletion_zero p := by
  rw [r165SelfAdjoint_difference p P hP,hi]
  exact (omegaHaarCompletion_difference_zero_iff p (P U) (P U)).mpr rfl

theorem r176Projector_image_kernel_orthogonal (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (U V : R174Vector p)
    (hU : P U=U) (hV : P V=omegaHaarCompletion_zero p) :
    omegaHaarCompletion_pair p U V=𝟘 := by
  calc
    _ = omegaHaarCompletion_pair p (P U) V := by rw [hU]
    _ = omegaHaarCompletion_pair p U (P V) := hP U V
    _ = 𝟘 := by rw [hV,omegaHaarCompletion_pair_zero_right]

theorem r176Reflection_split (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U : R174Vector p) :
    let A := P U
    let B := omegaHaarCompletion_difference p U A
    P A=A ∧ P B=omegaHaarCompletion_zero p ∧ omegaHaarCompletion_pair p A B=𝟘 ∧
      r176TwistedPair p (r165ProjectorReflection p P) A A=omegaHaarCompletion_pair p A A ∧
      r176TwistedPair p (r165ProjectorReflection p P) B B= -omegaHaarCompletion_pair p B B := by
  dsimp only
  have h := r176Projector_residual_kernel p P hP hi U
  exact ⟨hi U,h,r176Projector_image_kernel_orthogonal p P hP _ _ (hi U) h,
    r176Reflection_pair_image p P _ _ (hi U),r176Reflection_pair_kernel p P _ _ h⟩

theorem r176TwistedSimple_not_skew (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (A B : R174Vector p) (h : r170OrthonormalFrame p A B)
    (hA : P A=A) (hB : P B=omegaHaarCompletion_zero p) :
    ¬ r176TwistedSkew p (r165ProjectorReflection p P) (r175SimpleAction p A B) := by
  intro he
  have hx := he A B
  have hAB := (omegaHaarCompletion_pair_comm p A B).trans h.2.2
  have h2 : r175SimpleAction p A B B=A := by
    unfold r175SimpleAction
    rw [h.2.1,h.2.2,neg_zero,r169Frame_first]
  rw [h2,r176Reflection_pair_kernel p P _ _ hB,
    r176Reflection_pair_image p P _ _ hA,h.1] at hx
  unfold r175SimpleAction at hx
  rw [r169Frame_pair_left,hAB,h.1,h.2.1,zero_mul,zero_add,mul_one,neg_neg] at hx
  have hp : (𝟘 : R175Scalar)<𝟙 := TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))
  have hn := TreeR.ofQ_lt_ofQ (TOField.neg_lt_neg (zero_lt_one (K := QStar)))
  rw [neg_zero,TreeR.ofQ_zero,TreeR.ofQ_neg,TreeR.ofQ_one,← hx] at hn
  exact TreeR.lt_irrefl _ (TreeR.lt_trans hp hn)

end Rootless
end LocalStar
