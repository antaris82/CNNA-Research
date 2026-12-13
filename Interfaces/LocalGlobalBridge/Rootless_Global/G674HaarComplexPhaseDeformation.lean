import Rootless_Global.G673HaarIntrinsicComplexForm

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r179PhaseForm (p : OmegaNode TreeN.zero) (P : R165Endo p) (q : r173RotationCoord) (U V : R174Vector p) : r173RotationCoord :=
  let h := omegaHaarCompletion_pair p U (P V)
  (omegaHaarCompletion_pair p U V + -h + (q.1*q.1 + -(q.2*q.2))*h,
    (q.2*q.1+q.1*q.2)*h)

def r179PhaseReal (p : OmegaNode TreeN.zero) (P : R165Endo p) (q : r173RotationCoord) (U : R174Vector p) :=
  omegaHaarCompletion_add p (omegaHaarCompletion_difference p U (P U)) (omegaHaarCompletion_scale p q.1 (P U))

def r179PhaseImag (p : OmegaNode TreeN.zero) (P : R165Endo p) (q : r173RotationCoord) (U : R174Vector p) :=
  omegaHaarCompletion_scale p q.2 (P U)

def r179ExternalComplexPair (p : OmegaNode TreeN.zero) (U V : R174Vector p × R174Vector p) : r173RotationCoord :=
  (omegaHaarCompletion_pair p U.1 V.1 + -omegaHaarCompletion_pair p U.2 V.2,
   omegaHaarCompletion_pair p U.1 V.2 + omegaHaarCompletion_pair p U.2 V.1)

theorem r179PhaseForm_zero (p : OmegaNode TreeN.zero) (P : R165Endo p) (U V : R174Vector p) :
    r179PhaseForm p P (𝟙,𝟘) U V=(omegaHaarCompletion_pair p U V,𝟘) := by
  unfold r179PhaseForm
  simp only [one_mul,zero_mul,mul_zero,neg_zero,add_zero,LocalStar.sub_add_cancel']

theorem r179PhaseQuarter_cert : polyCheck ((vv i0 + -vv i1)+ -vv i1) (-((vv i1+vv i1)+ -vv i0))=true := by decide +kernel

theorem r179PhaseForm_quarter (p : OmegaNode TreeN.zero) (P : R165Endo p) (U V : R174Vector p) :
    r179PhaseForm p P (𝟘,𝟙) U V=(-r176TwistedPair p (r165ProjectorReflection p P) U V,𝟘) := by
  rw [r176Reflection_pair]
  apply Prod.ext
  · change omegaHaarCompletion_pair p U V + -omegaHaarCompletion_pair p U (P V) +
      ((𝟘*𝟘 + -(𝟙*𝟙))*omegaHaarCompletion_pair p U (P V)) = _
    rw [zero_mul,one_mul,zero_add,neg_mul,one_mul,omegaRealTwo_mul_eq_add]
    exact polyCheck_sound (lookup [omegaHaarCompletion_pair p U V,omegaHaarCompletion_pair p U (P V)]) r179PhaseQuarter_cert
  · change (𝟙*𝟘+𝟘*𝟙)*omegaHaarCompletion_pair p U (P V)=𝟘
    rw [mul_zero,zero_mul,zero_add,zero_mul]

theorem r179Complement_image_pair (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U V : R174Vector p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_difference p U (P U)) (P V)=𝟘 := by
  rw [omegaHaarCompletion_pair_difference_left,r179Projected_pair p P hP hi U V,add_neg_cancel]

theorem r179Image_complement_pair (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U V : R174Vector p) :
    omegaHaarCompletion_pair p (P U) (omegaHaarCompletion_difference p V (P V))=𝟘 := by
  rw [omegaHaarCompletion_pair_difference_right,hP U V,r179Projected_pair p P hP hi U V,add_neg_cancel]

theorem r179Complement_pair (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U V : R174Vector p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_difference p U (P U)) (omegaHaarCompletion_difference p V (P V))=
    omegaHaarCompletion_pair p U V + -omegaHaarCompletion_pair p U (P V) := by
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    r179Image_complement_pair p P hP hi U V,neg_zero,add_zero]

theorem r179Phase_pullback_real (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (hi : ∀ U, P (P U)=P U) (q : r173RotationCoord) (U V : R174Vector p) :
    omegaHaarCompletion_pair p (r179PhaseReal p P q U) (r179PhaseReal p P q V)=
      omegaHaarCompletion_pair p U V + -omegaHaarCompletion_pair p U (P V) +
      (q.1*q.1)*omegaHaarCompletion_pair p U (P V) := by
  unfold r179PhaseReal
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
  simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    r179Complement_pair p P hP hi U V,r179Complement_image_pair p P hP hi U V,
    r179Image_complement_pair p P hP hi U V,r179Projected_pair p P hP hi U V,mul_zero,add_zero,zero_add,← mul_assoc]

theorem r179Phase_imag_pair (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (hi : ∀ U, P (P U)=P U) (q : r173RotationCoord) (U V : R174Vector p) :
    omegaHaarCompletion_pair p (r179PhaseImag p P q U) (r179PhaseImag p P q V)=
      (q.2*q.2)*omegaHaarCompletion_pair p U (P V) := by
  unfold r179PhaseImag
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc,r179Projected_pair p P hP hi U V]

theorem r179Phase_cross (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (hi : ∀ U, P (P U)=P U) (q : r173RotationCoord) (U V : R174Vector p) :
    omegaHaarCompletion_pair p (r179PhaseReal p P q U) (r179PhaseImag p P q V)=
      (q.1*q.2)*omegaHaarCompletion_pair p U (P V) := by
  unfold r179PhaseReal r179PhaseImag
  rw [omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_scale_right p (omegaHaarCompletion_difference p U (P U)) (P V) q.2,
    r179Complement_image_pair p P hP hi U V,mul_zero,zero_add,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc,
    r179Projected_pair p P hP hi U V]

theorem r179Phase_pullback_cert :
    polyCheck ((vv i0 + -vv i1 + (vv i2*vv i2)*vv i1)+ -((vv i3*vv i3)*vv i1))
      (vv i0 + -vv i1 + (vv i2*vv i2 + -(vv i3*vv i3))*vv i1)=true := by decide +kernel

theorem r179Phase_pullback (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (hi : ∀ U, P (P U)=P U) (q : r173RotationCoord) (U V : R174Vector p) :
    r179ExternalComplexPair p (r179PhaseReal p P q U,r179PhaseImag p P q U) (r179PhaseReal p P q V,r179PhaseImag p P q V)=
      r179PhaseForm p P q U V := by
  apply Prod.ext
  · change _ + -_ = _
    rw [r179Phase_pullback_real p P hP hi q U V,r179Phase_imag_pair p P hP hi q U V]
    exact polyCheck_sound (lookup [omegaHaarCompletion_pair p U V,omegaHaarCompletion_pair p U (P V),q.1,q.2]) r179Phase_pullback_cert
  · change omegaHaarCompletion_pair p (r179PhaseReal p P q U) (r179PhaseImag p P q V) +
      omegaHaarCompletion_pair p (r179PhaseImag p P q U) (r179PhaseReal p P q V) = _
    rw [r179Phase_cross p P hP hi q U V,omegaHaarCompletion_pair_comm p (r179PhaseImag p P q U) (r179PhaseReal p P q V),
      r179Phase_cross p P hP hi q V U]
    have hh : omegaHaarCompletion_pair p V (P U)=omegaHaarCompletion_pair p U (P V) :=
      (omegaHaarCompletion_pair_comm p V (P U)).trans (hP U V)
    rw [hh,← right_distrib]
    change (q.1*q.2+q.1*q.2)*omegaHaarCompletion_pair p U (P V) =
      (q.2*q.1+q.1*q.2)*omegaHaarCompletion_pair p U (P V)
    rw [mul_comm q.2 q.1]

end Rootless
end LocalStar
