import Rootless_Global.G671HaarResponseMixture

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r179Compression_symmetric_on (p : OmegaNode TreeN.zero) (E M : R165Endo p)
    (hE : R165SelfAdjoint p E) (hM : R165SelfAdjoint p M) (U V : R174Vector p)
    (hU : E U=U) (hV : E V=V) :
    omegaHaarCompletion_pair p (r179Compression p E M U) V=
      omegaHaarCompletion_pair p U (r179Compression p E M V) := by
  unfold r179Compression
  rw [hE (M U) V,hV,hM U V,← hE U (M V),hU]

theorem r179Centered_balance_cert :
    polyCheck
      (((((vv i0+vv i0)+(vv i0+vv i0)) + -(vv i1+vv i1)) + -((vv i1+vv i1) + -vv i2))+
       (((vv i1 + -vv i0)+(vv i1 + -vv i0))+((vv i1 + -vv i0)+(vv i1 + -vv i0))))
      (vv i2)=true := by decide +kernel

theorem r179Centered_balance (p : OmegaNode TreeN.zero) (M : R165Endo p) (U V : R174Vector p)
    (h : omegaHaarCompletion_pair p (M U) V=omegaHaarCompletion_pair p U (M V)) :
    omegaHaarCompletion_pair p (r165ProjectorReflection p M U) (r165ProjectorReflection p M V)+
      omegaRealTwo*(omegaRealTwo*r179Defect p M U V)=omegaHaarCompletion_pair p U V := by
  unfold r165ProjectorReflection r179Defect
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right]
  simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,h,omegaRealTwo_mul_eq_add]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p (M U) (M V),
    omegaHaarCompletion_pair p U (M V),omegaHaarCompletion_pair p U V]) r179Centered_balance_cert

theorem r179Centered_max_iff (p : OmegaNode TreeN.zero) (M : R165Endo p) (U : R174Vector p) :
    omegaRealTwo*(omegaRealTwo*r179Defect p M U U)=omegaHaarCompletion_pair p U U ↔
      r165ProjectorReflection p M U=omegaHaarCompletion_zero p := by
  have h := r179Centered_balance p M U U (omegaHaarCompletion_pair_comm p (M U) U)
  constructor
  · intro he
    rw [he] at h
    have hz : omegaHaarCompletion_pair p (r165ProjectorReflection p M U) (r165ProjectorReflection p M U)=𝟘 := by
      apply CRing.add_right_cancel (c:=omegaHaarCompletion_pair p U U)
      rw [h,zero_add]
    exact (omegaHaarCompletion_pair_definite p _).mp hz
  · intro he
    rw [he,omegaHaarCompletion_pair_zero_right,zero_add] at h
    exact h

theorem r179Centered_half_iff (p : OmegaNode TreeN.zero) (M : R165Endo p) (U : R174Vector p) :
    r165ProjectorReflection p M U=omegaHaarCompletion_zero p ↔
      M U=omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U := by
  unfold r165ProjectorReflection
  constructor
  · intro h
    have he := (omegaHaarCompletion_difference_zero_iff p _ _).mp h
    have hk := congrArg (omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one))) he
    rw [omegaHaarCompletion_scale_mul,r165Half_two,omegaHaarCompletion_scale_one] at hk
    exact hk
  · intro h
    rw [h,omegaHaarCompletion_scale_mul,r165Two_half,omegaHaarCompletion_scale_one]
    exact (omegaHaarCompletion_difference_zero_iff p U U).mpr rfl

theorem r179Half_max_iff (p : OmegaNode TreeN.zero) (M : R165Endo p) (U : R174Vector p) :
    omegaRealTwo*(omegaRealTwo*r179Defect p M U U)=omegaHaarCompletion_pair p U U ↔
      M U=omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U :=
  (r179Centered_max_iff p M U).trans (r179Centered_half_iff p M U)

theorem r179Sector_half_leak_iff (p : OmegaNode TreeN.zero) (E : R165Endo p) (a : OmegaHaarAnchorIndex)
    (hE : R165SelfAdjoint p E) (he : ∀ U, E (E U)=E U) (U : R174Vector p) (hU : E U=U) :
    omegaRealTwo*(omegaRealTwo*omegaHaarCompletion_pair p
      (r179Leak p E (omegaHaarCompletion_reminimize p a) U) (r179Leak p E (omegaHaarCompletion_reminimize p a) U))=
       omegaHaarCompletion_pair p U U ↔
    r179Compression p E (omegaHaarCompletion_reminimize p a) U=
       omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U := by
  rw [← r179Sector_compression_defect p a E hE he U U hU]
  exact r179Half_max_iff p _ U

theorem r179Centered_upper_bound (p : OmegaNode TreeN.zero) (M : R165Endo p) (U : R174Vector p) :
    omegaRealTwo*(omegaRealTwo*r179Defect p M U U) ≤ omegaHaarCompletion_pair p U U := by
  have h := r179Centered_balance p M U U (omegaHaarCompletion_pair_comm p (M U) U)
  have hp := TreeR.add_le_add_right (omegaRealTwo*(omegaRealTwo*r179Defect p M U U))
    (omegaHaarCompletion_pair_nonneg p (r165ProjectorReflection p M U))
  rw [zero_add,h] at hp
  exact hp

theorem r179Compression_centered_fixed (p : OmegaNode TreeN.zero) (E M : R165Endo p)
    (hE : R165SelfAdjoint p E) (he : ∀ U, E (E U)=E U) (U : R174Vector p) (hU : E U=U) :
    E (r165ProjectorReflection p (r179Compression p E M) U)=r165ProjectorReflection p (r179Compression p E M) U := by
  unfold r165ProjectorReflection
  rw [r165SelfAdjoint_difference p E hE,r165SelfAdjoint_scale p E hE,r179Compression_image p E M he U,hU]

theorem r179Compression_radical_iff (p : OmegaNode TreeN.zero) (E M : R165Endo p)
    (hE : R165SelfAdjoint p E) (he : ∀ U, E (E U)=E U) (U : R174Vector p) (hU : E U=U) :
    (∀ V, E V=V → omegaHaarCompletion_pair p V (r165ProjectorReflection p (r179Compression p E M) U)=𝟘) ↔
    r179Compression p E M U=omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U := by
  constructor
  · intro h
    apply (r179Centered_half_iff p _ U).mp
    exact (omegaHaarCompletion_pair_definite p _).mp
      (h _ (r179Compression_centered_fixed p E M hE he U hU))
  · intro h V _
    rw [(r179Centered_half_iff p _ U).mpr h,omegaHaarCompletion_pair_zero_right]

end Rootless
end LocalStar
