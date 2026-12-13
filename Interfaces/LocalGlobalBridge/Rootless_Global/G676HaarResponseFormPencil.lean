import Rootless_Global.G675HaarMixtureDilationAndSymmetry
import Rootless_Global.G653HaarMarkedTwistRanks

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r179Pencil (p : OmegaNode TreeN.zero) (P Q R : R165Endo p) (a b c d : R175Scalar) (U : R174Vector p) :=
  r176FourMode p U (r165ProjectorReflection p P U) (r165ProjectorReflection p Q U) (r165ProjectorReflection p R U) a b c d

theorem r179Pencil_pair (p : OmegaNode TreeN.zero) (P Q R : R165Endo p)
    (a b c d : R175Scalar) (U V : R174Vector p) :
    omegaHaarCompletion_pair p U (r179Pencil p P Q R a b c d V)=
      (a*omegaHaarCompletion_pair p U V+b*r176TwistedPair p (r165ProjectorReflection p P) U V)+
      (c*r176TwistedPair p (r165ProjectorReflection p Q) U V+d*r176TwistedPair p (r165ProjectorReflection p R) U V) := by
  unfold r179Pencil r176FourMode r176TwistedPair
  rw [omegaHaarCompletion_pair_add_right,r169Frame_pair_right,r169Frame_pair_right]

theorem r179Pencil_selfAdjoint (p : OmegaNode TreeN.zero) (P Q R : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q) (hR : R165SelfAdjoint p R)
    (a b c d : R175Scalar) : R165SelfAdjoint p (r179Pencil p P Q R a b c d) := by
  intro U V
  unfold r179Pencil r176FourMode
  rw [omegaHaarCompletion_pair_add_left,r169Frame_pair_left,r169Frame_pair_left,
    omegaHaarCompletion_pair_add_right,r169Frame_pair_right,r169Frame_pair_right,
    r177Reflection_selfAdjoint p P hP U V,r177Reflection_selfAdjoint p Q hQ U V,r177Reflection_selfAdjoint p R hR U V]

theorem r179Pencil_common_skew (p : OmegaNode TreeN.zero) (P Q R L : R165Endo p)
    (hL : OmegaHaarSkewOperator p L)
    (hP : r176TwistedSkew p (r165ProjectorReflection p P) L)
    (hQ : r176TwistedSkew p (r165ProjectorReflection p Q) L)
    (hR : r176TwistedSkew p (r165ProjectorReflection p R) L) (a b c d : R175Scalar) :
    r176TwistedSkew p (r179Pencil p P Q R a b c d) L := by
  intro U V
  unfold r176TwistedPair
  rw [r179Pencil_pair,r179Pencil_pair,hL U V,hP U V,hQ U V,hR U V]
  simp only [mul_neg,neg_add]

theorem r179MarkedNull_cancel_cert : polyCheck (vv i0*(vv i1*vv i2)+(-vv i1)*(vv i0*vv i2)) PE.zero=true := by decide +kernel

theorem r179Marked_mix_null (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hgap : let h := r164MarkedShellReciprocal ds
            let m := (𝟙 : R175Scalar) + -h
            m*m + -(h*h) ≠ 𝟘) :
    let w := omegaStep TreeN.zero v c
    let P := r164MarkedShellProjector p v cs
    let Q := r164MarkedShellProjector p w ds
    let B := Q (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let h := r164MarkedShellReciprocal ds
    let m := (𝟙 : R175Scalar)+ -h
    let U := r169Frame p C B m (-h)
    U ≠ omegaHaarCompletion_zero p ∧
      r165ProjectorReflection p (r179Mix p (TreeR.ofQ (eps (K := QStar) TreeN.one)) Q P) U=omegaHaarCompletion_zero p := by
  dsimp only
  let w := omegaStep TreeN.zero v c
  let P := r164MarkedShellProjector p v cs
  let Q := r164MarkedShellProjector p w ds
  let B := Q (r163EdgeUnit p (v,c))
  let C := r165ShellMode p w d ds
  let A := r165ShellMode p v c cs
  let h := r164MarkedShellReciprocal ds
  let m := (𝟙 : R175Scalar)+ -h
  let U := r169Frame p C B m (-h)
  have hBC : omegaHaarCompletion_pair p B C=h := r167MiddleShell_modes_pair p v c d ds hd hm
  have hCC : omegaHaarCompletion_pair p C C=m :=
    r167MarkedShell_mode_pair_self p w ds hd (w,d) (r167MarkedShell_outgoing_mem w d ds hm)
  have hUC : omegaHaarCompletion_pair p U C=m*m + -(h*h) := by
    unfold U
    rw [r169Frame_pair_left,hCC,hBC,neg_mul]
  have hP := r164MarkedShellProjector_selfAdjoint p v cs
  have hQ := r164MarkedShellProjector_selfAdjoint p w ds
  obtain ⟨_,hPB,hPC,_⟩ := r176OuterProjection_actions p v c d cs ds es hc hd he hm
  obtain ⟨_,hQB,hQC,_⟩ := r176MiddleProjection_actions p v c d cs ds es hc hd he hv
  change P B=omegaHaarCompletion_scale p m A at hPB
  change P C=omegaHaarCompletion_scale p h A at hPC
  change Q B=B at hQB
  change Q C=C at hQC
  have hp : P U=omegaHaarCompletion_zero p := by
    apply omegaHaarCompletion_pair_ext p
    intro V
    unfold U
    rw [r176SelfAdjoint_frame p P hP,hPC,hPB,r169Frame_pair_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_zero_right]
    exact polyCheck_sound (lookup [m,h,omegaHaarCompletion_pair p V A]) r179MarkedNull_cancel_cert
  have hq : Q U=U := by
    unfold U
    rw [r176SelfAdjoint_frame p Q hQ,hQB,hQC]
  change U ≠ omegaHaarCompletion_zero p ∧ _
  refine ⟨?_,r179Mix_half_radical p Q P U hq hp⟩
  intro hz
  rw [hz,omegaHaarCompletion_pair_zero_left] at hUC
  exact hgap hUC.symm

end Rootless
end LocalStar
