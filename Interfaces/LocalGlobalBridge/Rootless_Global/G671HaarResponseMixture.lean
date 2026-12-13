import Rootless_Global.G670HaarCompressionDefect
import Rootless_Global.G583HaarProjectorDefectAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r179Mix (p : OmegaNode TreeN.zero) (t : R175Scalar) (P Q : R165Endo p) (U : R174Vector p) : R174Vector p :=
  r169Frame p (P U) (Q U) t (𝟙 + -t)

theorem r179Mix_selfAdjoint (p : OmegaNode TreeN.zero) (t : R175Scalar) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q) : R165SelfAdjoint p (r179Mix p t P Q) := by
  intro U V
  unfold r179Mix
  rw [r169Frame_pair_left,r169Frame_pair_right,hP U V,hQ U V]

theorem r179Mix_pair (p : OmegaNode TreeN.zero) (t : R175Scalar) (P Q : R165Endo p) (U V : R174Vector p) :
    omegaHaarCompletion_pair p U (r179Mix p t P Q V)=
    t*omegaHaarCompletion_pair p U (P V)+(𝟙 + -t)*omegaHaarCompletion_pair p U (Q V) :=
  r169Frame_pair_right p (P V) (Q V) U t (𝟙 + -t)

theorem r179Mix_defect_cert :
    polyCheck
      ((vv i0*vv i1+(PE.one + -vv i0)*vv i2)+
       -(vv i0*(vv i0*vv i1+(PE.one + -vv i0)*vv i3)+(PE.one + -vv i0)*(vv i0*vv i4+(PE.one + -vv i0)*vv i2)))
      ((vv i0*(PE.one + -vv i0))*((vv i1 + -vv i3)+ -(vv i4 + -vv i2)))=true := by decide +kernel

theorem r179Mix_defect (p : OmegaNode TreeN.zero) (t : R175Scalar) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U) (U V : R174Vector p) :
    r179Defect p (r179Mix p t P Q) U V = (t*(𝟙 + -t))*
      omegaHaarCompletion_pair p (omegaHaarCompletion_difference p (P U) (Q U))
        (omegaHaarCompletion_difference p (P V) (Q V)) := by
  unfold r179Defect r179Mix
  rw [r169Frame_pair_right p (P V) (Q V) U]
  rw [r169Frame_pair_left,r169Frame_pair_right,r169Frame_pair_right]
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,r179Projected_pair p P hP hp U V,r179Projected_pair p Q hQ hq U V]
  exact polyCheck_sound (lookup [t,omegaHaarCompletion_pair p U (P V),omegaHaarCompletion_pair p U (Q V),
    omegaHaarCompletion_pair p (P U) (Q V),omegaHaarCompletion_pair p (Q U) (P V)]) r179Mix_defect_cert

theorem r179Mix_defect_nonneg (p : OmegaNode TreeN.zero) (t : R175Scalar) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U)
    (ht : 𝟘 ≤ t) (hs : 𝟘 ≤ 𝟙 + -t) (U : R174Vector p) :
    𝟘 ≤ r179Defect p (r179Mix p t P Q) U U := by
  rw [r179Mix_defect p t P Q hP hQ hp hq U U]
  apply (TreeR.nonneg_iff _).2
  exact TreeR.rnonneg_mul (TreeR.rnonneg_mul ((TreeR.nonneg_iff _).1 ht) ((TreeR.nonneg_iff _).1 hs))
    ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_pair_nonneg p _))

theorem r179Mix_defect_zero_iff (p : OmegaNode TreeN.zero) (t : R175Scalar) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U)
    (ht : t ≠ 𝟘) (hs : 𝟙 + -t ≠ 𝟘) (U : R174Vector p) :
    r179Defect p (r179Mix p t P Q) U U=𝟘 ↔ P U=Q U := by
  rw [r179Mix_defect p t P Q hP hQ hp hq U U]
  constructor
  · intro h
    have hn := TreeR.mul_ne_zero' ht hs
    have hz : omegaHaarCompletion_pair p (omegaHaarCompletion_difference p (P U) (Q U))
        (omegaHaarCompletion_difference p (P U) (Q U))=𝟘 := by
      apply TreeR.mul_left_cancel_of_ne hn
      rw [h,mul_zero]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp ((omegaHaarCompletion_pair_definite p _).mp hz)
  · intro h
    rw [(omegaHaarCompletion_difference_zero_iff p _ _).mpr h,omegaHaarCompletion_pair_zero_right,mul_zero]

theorem r179Compressed_mix_defect (p : OmegaNode TreeN.zero) (t : R175Scalar) (E P Q : R165Endo p)
    (hE : R165SelfAdjoint p E) (he : ∀ U, E (E U)=E U)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U) (U V : R174Vector p) (hU : E U=U) :
    r179Defect p (r179Compression p E (r179Mix p t P Q)) U V =
      (t*(𝟙 + -t))*omegaHaarCompletion_pair p (omegaHaarCompletion_difference p (P U) (Q U))
        (omegaHaarCompletion_difference p (P V) (Q V)) +
      omegaHaarCompletion_pair p (r179Leak p E (r179Mix p t P Q) U) (r179Leak p E (r179Mix p t P Q) V) := by
  rw [r179Compression_defect p E _ hE he U V hU,r179Mix_defect p t P Q hP hQ hp hq U V]

theorem r179Sector_mix_defect (p : OmegaNode TreeN.zero) (t : R175Scalar) (a d : OmegaHaarAnchorIndex) (U V : R174Vector p) :
    r179Defect p (r179Mix p t (omegaHaarCompletion_reminimize p a) (omegaHaarCompletion_reminimize p d)) U V =
    (t*(𝟙 + -t))*omegaHaarCompletion_pair p (omegaHaarProjectorDifference p a d U) (omegaHaarProjectorDifference p a d V) :=
  r179Mix_defect p t _ _ (omegaHaarCompletion_reminimize_selfAdjoint p a) (omegaHaarCompletion_reminimize_selfAdjoint p d)
    (omegaHaarCompletion_reminimize_idem p a) (omegaHaarCompletion_reminimize_idem p d) U V

theorem r179Frame_sector_mix_defect (p : OmegaNode TreeN.zero) (F : R175Frame p)
    (t : R175Scalar) (a d : OmegaHaarAnchorIndex) (x y : R175Coordinates) :
    let E := r179FrameProjection p F
    let P := omegaHaarCompletion_reminimize p a
    let Q := omegaHaarCompletion_reminimize p d
    let M := r179Mix p t P Q
    let U := r175Embed p F x
    let V := r175Embed p F y
    r179Defect p (r179Compression p E M) U V=
      (t*(𝟙 + -t))*omegaHaarCompletion_pair p (omegaHaarProjectorDifference p a d U) (omegaHaarProjectorDifference p a d V)+
      omegaHaarCompletion_pair p (r179Leak p E M U) (r179Leak p E M V) := by
  dsimp only
  exact r179Compressed_mix_defect p t _ _ _ (r179FrameProjection_selfAdjoint p F) (r179FrameProjection_idem p F)
    (omegaHaarCompletion_reminimize_selfAdjoint p a) (omegaHaarCompletion_reminimize_selfAdjoint p d)
    (omegaHaarCompletion_reminimize_idem p a) (omegaHaarCompletion_reminimize_idem p d) _ _ (r179FrameProjection_fixed p F x)

end Rootless
end LocalStar
