import Rootless_Global.G674HaarComplexPhaseDeformation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r179DirectPair (p : OmegaNode TreeN.zero) (U V : R174Vector p × R174Vector p) : R175Scalar :=
  omegaHaarCompletion_pair p U.1 V.1+omegaHaarCompletion_pair p U.2 V.2

def r179MixLift (p : OmegaNode TreeN.zero) (r s : R175Scalar) (U : R174Vector p) : R174Vector p × R174Vector p :=
  (omegaHaarCompletion_scale p r U,omegaHaarCompletion_scale p s U)

def r179DirectProjector (p : OmegaNode TreeN.zero) (P Q : R165Endo p) (U : R174Vector p × R174Vector p) : R174Vector p × R174Vector p :=
  (P U.1,Q U.2)

theorem r179DirectProjector_idem (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U) (U : R174Vector p × R174Vector p) :
    r179DirectProjector p P Q (r179DirectProjector p P Q U)=r179DirectProjector p P Q U := by
  change (P (P U.1),Q (Q U.2))=(P U.1,Q U.2)
  rw [hp U.1,hq U.2]

theorem r179DirectProjector_selfAdjoint (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hp : R165SelfAdjoint p P) (hq : R165SelfAdjoint p Q) (U V : R174Vector p × R174Vector p) :
    r179DirectPair p (r179DirectProjector p P Q U) V=r179DirectPair p U (r179DirectProjector p P Q V) := by
  change omegaHaarCompletion_pair p (P U.1) V.1+omegaHaarCompletion_pair p (Q U.2) V.2=
    omegaHaarCompletion_pair p U.1 (P V.1)+omegaHaarCompletion_pair p U.2 (Q V.2)
  rw [hp U.1 V.1,hq U.2 V.2]

theorem r179MixLift_pair (p : OmegaNode TreeN.zero) (r s : R175Scalar) (h : r*r+s*s=𝟙) (U V : R174Vector p) :
    r179DirectPair p (r179MixLift p r s U) (r179MixLift p r s V)=omegaHaarCompletion_pair p U V := by
  unfold r179DirectPair r179MixLift
  simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc]
  rw [← right_distrib,h,one_mul]

theorem r179Mix_dilation (p : OmegaNode TreeN.zero) (r s t : R175Scalar) (hr : r*r=t) (hs : s*s=𝟙 + -t)
    (P Q : R165Endo p) (hp : R165SelfAdjoint p P) (hq : R165SelfAdjoint p Q) (U V : R174Vector p) :
    r179DirectPair p (r179MixLift p r s U) (r179DirectProjector p P Q (r179MixLift p r s V))=
    omegaHaarCompletion_pair p U (r179Mix p t P Q V) := by
  change omegaHaarCompletion_pair p (omegaHaarCompletion_scale p r U) (P (omegaHaarCompletion_scale p r V))+
    omegaHaarCompletion_pair p (omegaHaarCompletion_scale p s U) (Q (omegaHaarCompletion_scale p s V))=_
  rw [r165SelfAdjoint_scale p P hp r V,r165SelfAdjoint_scale p Q hq s V]
  simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc,hr,hs]
  exact (r179Mix_pair p t P Q U V).symm

theorem r179Mix_common_skew (p : OmegaNode TreeN.zero) (t : R175Scalar) (P Q L : R165Endo p)
    (hP : r176TwistedSkew p P L) (hQ : r176TwistedSkew p Q L) :
    r176TwistedSkew p (r179Mix p t P Q) L := by
  intro U V
  unfold r176TwistedPair
  rw [r179Mix_pair,r179Mix_pair]
  have hp := hP U V
  have hq := hQ U V
  unfold r176TwistedPair at hp hq
  rw [hp,hq,mul_neg,mul_neg,neg_add]

theorem r179Mix_of_common_image_kernel (p : OmegaNode TreeN.zero) (P Q : R165Endo p) (U : R174Vector p)
    (hp : P U=U) (hq : Q U=omegaHaarCompletion_zero p) (t : R175Scalar) :
    r179Mix p t P Q U=omegaHaarCompletion_scale p t U := by
  unfold r179Mix r169Frame
  rw [hp,hq,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem r179Mix_half_radical (p : OmegaNode TreeN.zero) (P Q : R165Endo p) (U : R174Vector p)
    (hp : P U=U) (hq : Q U=omegaHaarCompletion_zero p) :
    r165ProjectorReflection p (r179Mix p (TreeR.ofQ (eps (K := QStar) TreeN.one)) P Q) U=omegaHaarCompletion_zero p := by
  apply (r179Centered_half_iff p _ U).mpr
  exact r179Mix_of_common_image_kernel p P Q U hp hq _

end Rootless
end LocalStar
