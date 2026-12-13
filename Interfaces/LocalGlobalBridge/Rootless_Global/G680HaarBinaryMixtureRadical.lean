import Rootless_Global.G679HaarCommonPencilSymmetry

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn
theorem r180Half_complement : (𝟙 : R175Scalar) + -TreeR.ofQ (eps (K := QStar) TreeN.one)=TreeR.ofQ (eps (K := QStar) TreeN.one) := by
  calc
    _ = (TreeR.ofQ (eps (K := QStar) TreeN.one)+TreeR.ofQ (eps (K := QStar) TreeN.one)) + -TreeR.ofQ (eps (K := QStar) TreeN.one) := by rw [r165Half_add]
    _ = _ := by rw [add_assoc,add_neg_cancel,add_zero]

theorem r180HalfMix_centered (p : OmegaNode TreeN.zero) (P Q : R165Endo p) (U : R174Vector p) :
    r165ProjectorReflection p (r179Mix p (TreeR.ofQ (eps (K := QStar) TreeN.one)) P Q) U =
      omegaHaarCompletion_difference p (omegaHaarCompletion_add p (P U) (Q U)) U := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  unfold r165ProjectorReflection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,r179Mix_pair,r180Half_complement,left_distrib,
    ← mul_assoc,r165Two_half,one_mul,← mul_assoc,r165Two_half,one_mul,omegaHaarCompletion_pair_add_right]

theorem r180HalfMix_sum_iff (p : OmegaNode TreeN.zero) (P Q : R165Endo p) (U : R174Vector p) :
    r165ProjectorReflection p (r179Mix p (TreeR.ofQ (eps (K := QStar) TreeN.one)) P Q) U=omegaHaarCompletion_zero p ↔
    omegaHaarCompletion_add p (P U) (Q U)=U := by
  rw [r180HalfMix_centered,omegaHaarCompletion_difference_zero_iff]

theorem r180Projector_sum_cross_zero (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hp : ∀ U, P (P U)=P U)
    (U : R174Vector p) (h : omegaHaarCompletion_add p (P U) (Q U)=U) :
    P (Q U)=omegaHaarCompletion_zero p := by
  have he := congrArg P h
  rw [r176SelfAdjoint_add p P hP,hp U] at he
  apply omegaHaarCompletion_pair_ext p
  intro V
  have hh := congrArg (omegaHaarCompletion_pair p V) he
  rw [omegaHaarCompletion_pair_add_right] at hh
  rw [omegaHaarCompletion_pair_zero_right]
  apply CRing.add_left_cancel (a:=omegaHaarCompletion_pair p V (P U))
  rw [hh,add_zero]

theorem r180HalfMix_radical_decomposition (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U) (U : R174Vector p) :
    r180Radical p (r165ProjectorReflection p (r179Mix p (TreeR.ofQ (eps (K := QStar) TreeN.one)) P Q)) U ↔
    ∃ A B : R174Vector p, U=omegaHaarCompletion_add p A B ∧
      P A=A ∧ Q A=omegaHaarCompletion_zero p ∧ Q B=B ∧ P B=omegaHaarCompletion_zero p ∧
      omegaHaarCompletion_pair p A B=𝟘 := by
  rw [r180Radical_iff,r180HalfMix_sum_iff]
  constructor
  · intro h
    have hPB := r180Projector_sum_cross_zero p P Q hP hp U h
    have hQA := r180Projector_sum_cross_zero p Q P hQ hq U ((omegaHaarCompletion_add_comm p _ _).trans h)
    exact ⟨P U,Q U,h.symm,hp U,hQA,hq U,hPB,r176Projector_image_kernel_orthogonal p P hP _ _ (hp U) hPB⟩
  · rintro ⟨A,B,hU,hA,hQA,hB,hPB,_⟩
    have h1 : P U=A := by
      rw [hU,r176SelfAdjoint_add p P hP,hA,hPB,omegaHaarCompletion_add_zero]
    have h2 : Q U=B := by
      rw [hU,r176SelfAdjoint_add p Q hQ,hQA,hB,omegaHaarCompletion_zero_add]
    rw [h1,h2]
    exact hU.symm

theorem r180Half_factor_cert : polyCheck (vv i0*(vv i0*((vv i1*vv i1)*vv i2)))
    ((vv i0*vv i1)*((vv i0*vv i1)*vv i2))=true := by decide +kernel

theorem r180Half_factor (x : R175Scalar) : omegaRealTwo*(omegaRealTwo*((TreeR.ofQ (eps (K := QStar) TreeN.one)*TreeR.ofQ (eps (K := QStar) TreeN.one))*x))=x := by
  calc
    _ = (omegaRealTwo*TreeR.ofQ (eps (K := QStar) TreeN.one))*((omegaRealTwo*TreeR.ofQ (eps (K := QStar) TreeN.one))*x) :=
      polyCheck_sound (lookup [omegaRealTwo,TreeR.ofQ (eps (K := QStar) TreeN.one),x]) r180Half_factor_cert
    _ = _ := by rw [r165Two_half,one_mul,one_mul]

theorem r180TwoProjectors_energy_partition (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U) (U : R174Vector p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_difference p (P U) (Q U)) (omegaHaarCompletion_difference p (P U) (Q U)) +
    omegaHaarCompletion_pair p (omegaHaarCompletion_difference p (omegaHaarCompletion_add p (P U) (Q U)) U)
      (omegaHaarCompletion_difference p (omegaHaarCompletion_add p (P U) (Q U)) U) = omegaHaarCompletion_pair p U U := by
  have h := r179Centered_balance p (r179Mix p (TreeR.ofQ (eps (K := QStar) TreeN.one)) P Q) U U
    (omegaHaarCompletion_pair_comm p _ U)
  rw [r180HalfMix_centered,r179Mix_defect p _ P Q hP hQ hp hq U U,r180Half_complement,
    r180Half_factor] at h
  exact (add_comm _ _).trans h

theorem r180Binary_balance_cert : polyCheck
    ((vv i2+((vv i0+vv i0 + -PE.one)*(vv i0+vv i0 + -PE.one))*vv i1)+
      (((vv i0*(PE.one + -vv i0))*vv i1+(vv i0*(PE.one + -vv i0))*vv i1)+
       ((vv i0*(PE.one + -vv i0))*vv i1+(vv i0*(PE.one + -vv i0))*vv i1)))
    (vv i1+vv i2)=true := by decide +kernel

theorem r180Binary_balance_scalar (t x y : R175Scalar) :
    (y+((t+t + -𝟙)*(t+t + -𝟙))*x)+omegaRealTwo*(omegaRealTwo*((t*(𝟙 + -t))*x))=x+y := by
  simp only [omegaRealTwo_mul_eq_add]
  exact polyCheck_sound (lookup [t,x,y]) r180Binary_balance_cert

theorem r180Binary_centered_energy (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U) (t : R175Scalar) (U : R174Vector p) :
    let A := omegaHaarCompletion_difference p (P U) (Q U)
    let Z := omegaHaarCompletion_difference p (omegaHaarCompletion_add p (P U) (Q U)) U
    let H := r165ProjectorReflection p (r179Mix p t P Q) U
    let B := omegaHaarCompletion_scale p (t+t + -𝟙) A
    omegaHaarCompletion_pair p H H=omegaHaarCompletion_pair p Z Z+omegaHaarCompletion_pair p B B := by
  dsimp only
  have h := r179Centered_balance p (r179Mix p t P Q) U U (omegaHaarCompletion_pair_comm p _ U)
  rw [r179Mix_defect p t P Q hP hQ hp hq U U] at h
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc]
  apply CRing.add_right_cancel (c:=omegaRealTwo*(omegaRealTwo*((t*(𝟙 + -t))*
    omegaHaarCompletion_pair p (omegaHaarCompletion_difference p (P U) (Q U))
      (omegaHaarCompletion_difference p (P U) (Q U)))))
  exact h.trans ((r180Binary_balance_scalar t _ _).trans (r180TwoProjectors_energy_partition p P Q hP hQ hp hq U)).symm

theorem r180Nonneg_sum_zero (x y : R175Scalar) (hx : TreeR.RNonneg x) (hy : TreeR.RNonneg y) (h : x+y=𝟘) :
    x=𝟘 ∧ y=𝟘 := by
  have he := CRing.neg_eq_of_add_eq_zero h
  have hn : TreeR.RNonneg (-x) := by rw [he]; exact hy
  have hz := TreeR.rnonneg_antisymm hx hn
  exact ⟨hz,by rw [hz,neg_zero] at he; exact he.symm⟩

theorem r180Binary_offHalf_radical_zero (p : OmegaNode TreeN.zero) (P Q : R165Endo p)
    (hP : R165SelfAdjoint p P) (hQ : R165SelfAdjoint p Q)
    (hp : ∀ U, P (P U)=P U) (hq : ∀ U, Q (Q U)=Q U) (t : R175Scalar) (ht : t+t≠𝟙)
    (U : R174Vector p) (h : r180Radical p (r165ProjectorReflection p (r179Mix p t P Q)) U) :
    U=omegaHaarCompletion_zero p := by
  let A := omegaHaarCompletion_difference p (P U) (Q U)
  let Z := omegaHaarCompletion_difference p (omegaHaarCompletion_add p (P U) (Q U)) U
  let B := omegaHaarCompletion_scale p (t+t + -𝟙) A
  have he := r180Binary_centered_energy p P Q hP hQ hp hq t U
  change omegaHaarCompletion_pair p (r165ProjectorReflection p (r179Mix p t P Q) U)
    (r165ProjectorReflection p (r179Mix p t P Q) U)=omegaHaarCompletion_pair p Z Z+omegaHaarCompletion_pair p B B at he
  rw [(r180Radical_iff p _ U).mp h,omegaHaarCompletion_pair_zero_right] at he
  obtain ⟨hz,hb⟩ := r180Nonneg_sum_zero _ _ ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_pair_nonneg p Z))
    ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_pair_nonneg p B)) he.symm
  have hn : t+t + -𝟙≠𝟘 := fun hh => ht (CRing.eq_of_add_neg_eq_zero hh)
  unfold B at hb
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right] at hb
  have ha := TreeR.eq_zero_of_mul_eq_zero_of_ne hn (TreeR.eq_zero_of_mul_eq_zero_of_ne hn hb)
  have hsum := r180TwoProjectors_energy_partition p P Q hP hQ hp hq U
  change omegaHaarCompletion_pair p A A+omegaHaarCompletion_pair p Z Z=omegaHaarCompletion_pair p U U at hsum
  rw [ha,hz,add_zero] at hsum
  exact (omegaHaarCompletion_pair_definite p U).mp hsum.symm

end Rootless
end LocalStar
