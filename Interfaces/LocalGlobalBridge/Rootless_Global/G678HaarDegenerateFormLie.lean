import Rootless_Global.G677HaarCliffordFormPencil

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r180Radical (p : OmegaNode TreeN.zero) (T : R165Endo p) (U : R174Vector p) : Prop :=
  ∀ V, r176TwistedPair p T V U=𝟘

theorem r180Radical_iff (p : OmegaNode TreeN.zero) (T : R165Endo p) (U : R174Vector p) :
    r180Radical p T U ↔ T U=omegaHaarCompletion_zero p := by
  constructor
  · intro h
    apply omegaHaarCompletion_pair_ext p
    intro V
    rw [omegaHaarCompletion_pair_zero_right]
    exact h V
  · intro h V
    unfold r176TwistedPair
    rw [h,omegaHaarCompletion_pair_zero_right]

theorem r180Radical_preserved (p : OmegaNode TreeN.zero) (T L : R165Endo p)
    (hL : r176TwistedSkew p T L) (U : R174Vector p) (hU : r180Radical p T U) :
    r180Radical p T (L U) := by
  intro V
  have h := hL V U
  rw [hU (L V)] at h
  have hh := congrArg (fun x : R175Scalar => -x) h
  rw [neg_zero,neg_neg] at hh
  exact hh.symm

theorem r180TwistedSkew_bracket (p : OmegaNode TreeN.zero) (T L M : R165Endo p)
    (hT : R165SelfAdjoint p T) (hL : r176TwistedSkew p T L) (hM : r176TwistedSkew p T M) :
    r176TwistedSkew p T (omegaHaarOperatorBracket p L M) := by
  intro U V
  unfold omegaHaarOperatorBracket r176TwistedPair
  rw [omegaHaarCompletion_pair_difference_left,r165SelfAdjoint_difference p T hT,
    omegaHaarCompletion_pair_difference_right]
  have h1 := hL (M U) V
  have h2 := hM U (L V)
  have h3 := hM (L U) V
  have h4 := hL U (M V)
  unfold r176TwistedPair at h1 h2 h3 h4
  rw [h1,h2,h3,h4,neg_neg,neg_neg]
  exact (CRing.neg_sub' _ _).symm

theorem r180Radical_add (p : OmegaNode TreeN.zero) (T : R165Endo p) (hT : R165SelfAdjoint p T)
    (U V : R174Vector p) (hU : r180Radical p T U) (hV : r180Radical p T V) :
    r180Radical p T (omegaHaarCompletion_add p U V) := by
  apply (r180Radical_iff p T _).mpr
  rw [r176SelfAdjoint_add p T hT,(r180Radical_iff p T U).mp hU,
    (r180Radical_iff p T V).mp hV,omegaHaarCompletion_add_zero]

theorem r180Radical_scale (p : OmegaNode TreeN.zero) (T : R165Endo p) (hT : R165SelfAdjoint p T)
    (U : R174Vector p) (s : R175Scalar) (hU : r180Radical p T U) :
    r180Radical p T (omegaHaarCompletion_scale p s U) := by
  apply (r180Radical_iff p T _).mpr
  rw [r165SelfAdjoint_scale p T hT,(r180Radical_iff p T U).mp hU,omegaHaarCompletion_scale_zeroVector]

theorem r180Radical_difference_congruence (p : OmegaNode TreeN.zero) (T : R165Endo p)
    (hT : R165SelfAdjoint p T) (U V A B : R174Vector p)
    (hUV : r180Radical p T (omegaHaarCompletion_difference p U V))
    (hAB : r180Radical p T (omegaHaarCompletion_difference p A B)) :
    r176TwistedPair p T U A=r176TwistedPair p T V B := by
  have h1 := (r180Radical_iff p T _).mp hUV
  have h2 := (r180Radical_iff p T _).mp hAB
  rw [r165SelfAdjoint_difference p T hT] at h1 h2
  have he := (omegaHaarCompletion_difference_zero_iff p _ _).mp h1
  have hf := (omegaHaarCompletion_difference_zero_iff p _ _).mp h2
  unfold r176TwistedPair
  rw [← hT U A,he,hT V A,hf]

theorem r180RestrictedRadical_preserved (p : OmegaNode TreeN.zero) (E T L : R165Endo p)
    (hL : r176TwistedSkew p T L) (hW : ∀ U, E U=U → E (L U)=L U)
    (U : R174Vector p) (hU : E U=U)
    (hrad : ∀ V, E V=V → r176TwistedPair p T V U=𝟘) :
    E (L U)=L U ∧ ∀ V, E V=V → r176TwistedPair p T V (L U)=𝟘 := by
  refine ⟨hW U hU,?_⟩
  intro V hV
  have h := hL V U
  rw [hrad (L V) (hW V hV)] at h
  have hh := congrArg (fun x : R175Scalar => -x) h
  rw [neg_zero,neg_neg] at hh
  exact hh.symm

theorem r180HalfMode_preserved (p : OmegaNode TreeN.zero) (E M L : R165Endo p)
    (hE : R165SelfAdjoint p E) (he : ∀ U, E (E U)=E U)
    (hL : r176TwistedSkew p (r165ProjectorReflection p (r179Compression p E M)) L)
    (hW : ∀ U, E U=U → E (L U)=L U) (U : R174Vector p) (hU : E U=U)
    (hhalf : r179Compression p E M U=omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U) :
    r179Compression p E M (L U)=omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) (L U) := by
  have hr := (r179Compression_radical_iff p E M hE he U hU).mpr hhalf
  have ht := r180RestrictedRadical_preserved p E _ L hL hW U hU hr
  exact (r179Compression_radical_iff p E M hE he (L U) ht.1).mp ht.2

end Rootless
end LocalStar
