import Rootless_Global.G674HaarComplexPhaseDeformation
import Rootless_Global.G679HaarCommonPencilSymmetry

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

abbrev R180ComplexVector (p : OmegaNode TreeN.zero) := R174Vector p × R174Vector p

def r180ExternalPhase (p : OmegaNode TreeN.zero) (P : R165Endo p) (q : r173RotationCoord) (U : R180ComplexVector p) : R180ComplexVector p :=
  (omegaHaarCompletion_add p (omegaHaarCompletion_difference p U.1 (P U.1)) (r169Frame p (P U.1) (P U.2) q.1 (-q.2)),
   omegaHaarCompletion_add p (omegaHaarCompletion_difference p U.2 (P U.2)) (r169Frame p (P U.1) (P U.2) q.2 q.1))

theorem r180ExternalPhase_real_pair (p : OmegaNode TreeN.zero) (P : R165Endo p) (q : r173RotationCoord)
    (U : R180ComplexVector p) (V : R174Vector p) :
    omegaHaarCompletion_pair p V (r180ExternalPhase p P q U).1 =
    omegaHaarCompletion_pair p V U.1 + -omegaHaarCompletion_pair p V (P U.1) +
      (q.1*omegaHaarCompletion_pair p V (P U.1)+(-q.2)*omegaHaarCompletion_pair p V (P U.2)) := by
  unfold r180ExternalPhase
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,r169Frame_pair_right]

theorem r180ExternalPhase_imag_pair (p : OmegaNode TreeN.zero) (P : R165Endo p) (q : r173RotationCoord)
    (U : R180ComplexVector p) (V : R174Vector p) :
    omegaHaarCompletion_pair p V (r180ExternalPhase p P q U).2 =
    omegaHaarCompletion_pair p V U.2 + -omegaHaarCompletion_pair p V (P U.2) +
      (q.2*omegaHaarCompletion_pair p V (P U.1)+q.1*omegaHaarCompletion_pair p V (P U.2)) := by
  unfold r180ExternalPhase
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,r169Frame_pair_right]

theorem r180ExternalPhase_projected_real (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (q : r173RotationCoord)
    (U : R180ComplexVector p) (V : R174Vector p) :
    omegaHaarCompletion_pair p V (P (r180ExternalPhase p P q U).1)=
      q.1*omegaHaarCompletion_pair p V (P U.1)+(-q.2)*omegaHaarCompletion_pair p V (P U.2) := by
  rw [← hP V _,r180ExternalPhase_real_pair,hP V U.1,
    r179Projected_pair p P hP hi V U.1,r179Projected_pair p P hP hi V U.2,add_neg_cancel,zero_add]

theorem r180ExternalPhase_projected_imag (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (q : r173RotationCoord)
    (U : R180ComplexVector p) (V : R174Vector p) :
    omegaHaarCompletion_pair p V (P (r180ExternalPhase p P q U).2)=
      q.2*omegaHaarCompletion_pair p V (P U.1)+q.1*omegaHaarCompletion_pair p V (P U.2) := by
  rw [← hP V _,r180ExternalPhase_imag_pair,hP V U.2,
    r179Projected_pair p P hP hi V U.2,r179Projected_pair p P hP hi V U.1,add_neg_cancel,zero_add]

theorem r180PhaseComposition_real_cert : polyCheck
    (((vv i0 + -vv i1 + (vv i5*vv i1+(-vv i6)*vv i2)) + -(vv i5*vv i1+(-vv i6)*vv i2))+
      (vv i3*(vv i5*vv i1+(-vv i6)*vv i2)+(-vv i4)*(vv i6*vv i1+vv i5*vv i2)))
    (vv i0 + -vv i1 + ((vv i3*vv i5 + -(vv i4*vv i6))*vv i1+(-(vv i4*vv i5+vv i3*vv i6))*vv i2))=true := by decide +kernel

theorem r180PhaseComposition_imag_cert : polyCheck
    (((vv i0 + -vv i2 + (vv i6*vv i1+vv i5*vv i2)) + -(vv i6*vv i1+vv i5*vv i2))+
      (vv i4*(vv i5*vv i1+(-vv i6)*vv i2)+vv i3*(vv i6*vv i1+vv i5*vv i2)))
    (vv i0 + -vv i2 + ((vv i4*vv i5+vv i3*vv i6)*vv i1+(vv i3*vv i5 + -(vv i4*vv i6))*vv i2))=true := by decide +kernel

theorem r180ExternalPhase_comp (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (q r : r173RotationCoord) (U : R180ComplexVector p) :
    r180ExternalPhase p P q (r180ExternalPhase p P r U)=r180ExternalPhase p P (r173RotationMul q r) U := by
  apply Prod.ext
  · apply omegaHaarCompletion_pair_ext p
    intro V
    rw [r180ExternalPhase_real_pair p P q,r180ExternalPhase_real_pair p P r,
      r180ExternalPhase_projected_real p P hP hi,r180ExternalPhase_projected_imag p P hP hi,r180ExternalPhase_real_pair p P (r173RotationMul q r)]
    exact polyCheck_sound (lookup [omegaHaarCompletion_pair p V U.1,omegaHaarCompletion_pair p V (P U.1),
      omegaHaarCompletion_pair p V (P U.2),q.1,q.2,r.1,r.2]) r180PhaseComposition_real_cert
  · apply omegaHaarCompletion_pair_ext p
    intro V
    rw [r180ExternalPhase_imag_pair p P q,r180ExternalPhase_imag_pair p P r,
      r180ExternalPhase_projected_real p P hP hi,r180ExternalPhase_projected_imag p P hP hi,r180ExternalPhase_imag_pair p P (r173RotationMul q r)]
    exact polyCheck_sound (lookup [omegaHaarCompletion_pair p V U.2,omegaHaarCompletion_pair p V (P U.1),
      omegaHaarCompletion_pair p V (P U.2),q.1,q.2,r.1,r.2]) r180PhaseComposition_imag_cert

theorem r180ExternalPhase_one (p : OmegaNode TreeN.zero) (P : R165Endo p) (U : R180ComplexVector p) :
    r180ExternalPhase p P r173RotationOne U=U := by
  apply Prod.ext
  · apply omegaHaarCompletion_pair_ext p
    intro V
    rw [r180ExternalPhase_real_pair]
    simp only [r173RotationOne,one_mul,neg_zero,zero_mul,add_zero,LocalStar.sub_add_cancel']
  · apply omegaHaarCompletion_pair_ext p
    intro V
    rw [r180ExternalPhase_imag_pair]
    simp only [r173RotationOne,one_mul,zero_mul,zero_add,LocalStar.sub_add_cancel']

theorem r180ExternalPhase_inverse (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (q : r173RotationCoord) (hq : r173RotationUnit q)
    (U : R180ComplexVector p) :
    r180ExternalPhase p P q (r180ExternalPhase p P (r173RotationInv q) U)=U ∧
    r180ExternalPhase p P (r173RotationInv q) (r180ExternalPhase p P q U)=U := by
  constructor
  · rw [r180ExternalPhase_comp p P hP hi,r173Rotation_mul_inv q hq,r180ExternalPhase_one]
  · rw [r180ExternalPhase_comp p P hP hi,r173Rotation_mul_comm (r173RotationInv q) q,r173Rotation_mul_inv q hq,r180ExternalPhase_one]

theorem r180ExternalPhase_zero (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P) (q : r173RotationCoord) :
    r180ExternalPhase p P q (omegaHaarCompletion_zero p,omegaHaarCompletion_zero p)=(omegaHaarCompletion_zero p,omegaHaarCompletion_zero p) := by
  apply Prod.ext
  · apply omegaHaarCompletion_pair_ext p
    intro V
    rw [r180ExternalPhase_real_pair]
    simp only [r165SelfAdjoint_zero p P hP,omegaHaarCompletion_pair_zero_right,neg_zero,mul_zero,add_zero]
  · apply omegaHaarCompletion_pair_ext p
    intro V
    rw [r180ExternalPhase_imag_pair]
    simp only [r165SelfAdjoint_zero p P hP,omegaHaarCompletion_pair_zero_right,neg_zero,mul_zero,add_zero]

theorem r180ExternalPair_definite_radical (p : OmegaNode TreeN.zero) (U : R180ComplexVector p)
    (h : ∀ V : R180ComplexVector p, r179ExternalComplexPair p V U=(𝟘,𝟘)) :
    U=(omegaHaarCompletion_zero p,omegaHaarCompletion_zero p) := by
  apply Prod.ext
  · apply (omegaHaarCompletion_pair_definite p U.1).mp
    have he := congrArg Prod.fst (h (U.1,omegaHaarCompletion_zero p))
    change omegaHaarCompletion_pair p U.1 U.1 + -omegaHaarCompletion_pair p (omegaHaarCompletion_zero p) U.2=𝟘 at he
    rw [omegaHaarCompletion_pair_zero_left,neg_zero,add_zero] at he
    exact he
  · apply (omegaHaarCompletion_pair_definite p U.2).mp
    have he := congrArg Prod.snd (h (U.2,omegaHaarCompletion_zero p))
    change omegaHaarCompletion_pair p U.2 U.2+omegaHaarCompletion_pair p (omegaHaarCompletion_zero p) U.1=𝟘 at he
    rw [omegaHaarCompletion_pair_zero_left,add_zero] at he
    exact he

def r180ComplexPhasePullback (p : OmegaNode TreeN.zero) (P : R165Endo p) (q : r173RotationCoord)
    (U V : R180ComplexVector p) :=
  r179ExternalComplexPair p (r180ExternalPhase p P q U) (r180ExternalPhase p P q V)

theorem r180ComplexPhase_nondegenerate (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (q : r173RotationCoord) (hq : r173RotationUnit q)
    (U : R180ComplexVector p) (h : ∀ V : R180ComplexVector p, r180ComplexPhasePullback p P q V U=(𝟘,𝟘)) :
    U=(omegaHaarCompletion_zero p,omegaHaarCompletion_zero p) := by
  have he : r180ExternalPhase p P q U=(omegaHaarCompletion_zero p,omegaHaarCompletion_zero p) := by
    apply r180ExternalPair_definite_radical p
    intro V
    have ht := h (r180ExternalPhase p P (r173RotationInv q) V)
    unfold r180ComplexPhasePullback at ht
    rw [(r180ExternalPhase_inverse p P hP hi q hq V).1] at ht
    exact ht
  have ht := congrArg (r180ExternalPhase p P (r173RotationInv q)) he
  rw [(r180ExternalPhase_inverse p P hP hi q hq U).2,r180ExternalPhase_zero p P hP] at ht
  exact ht

end Rootless
end LocalStar
