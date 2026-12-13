import Rootless_Global.G678HaarDegenerateFormLie

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r180Skew_diagonal_zero (p : OmegaNode TreeN.zero) (L : R165Endo p)
    (hL : OmegaHaarSkewOperator p L) (U : R174Vector p) :
    omegaHaarCompletion_pair p (L U) U=𝟘 := by
  have h := hL U U
  rw [omegaHaarCompletion_pair_comm p U (L U)] at h
  have hh : omegaHaarCompletion_pair p (L U) U+omegaHaarCompletion_pair p (L U) U=𝟘 := by
    calc
      _ = -omegaHaarCompletion_pair p (L U) U+omegaHaarCompletion_pair p (L U) U := congrArg (fun x => x+omegaHaarCompletion_pair p (L U) U) h
      _ = 𝟘 := neg_add_cancel _
  rw [← omegaRealTwo_mul_eq_add] at hh
  have hk := congrArg (fun x : R175Scalar => (TreeR.ofQ (eps (K := QStar) TreeN.one))*x) hh
  rw [← mul_assoc,r165Half_two,one_mul,mul_zero] at hk
  exact hk

theorem r180Skew_line_zero (p : OmegaNode TreeN.zero) (L : R165Endo p)
    (hL : OmegaHaarSkewOperator p L) (A : R174Vector p) (k : R175Scalar)
    (h : L A=omegaHaarCompletion_scale p k A) : L A=omegaHaarCompletion_zero p := by
  apply (omegaHaarCompletion_pair_definite p _).mp
  calc
    _ = omegaHaarCompletion_pair p (L A) (omegaHaarCompletion_scale p k A) := congrArg (omegaHaarCompletion_pair p (L A)) h
    _ = 𝟘 := by rw [omegaHaarCompletion_pair_scale_right,r180Skew_diagonal_zero p L hL A,mul_zero]

theorem r180Skew_frame (p : OmegaNode TreeN.zero) (L : R165Endo p) (hL : OmegaHaarSkewOperator p L)
    (A B : R174Vector p) (x y : R175Scalar) : L (r169Frame p A B x y)=r169Frame p (L A) (L B) x y := by
  unfold r169Frame
  rw [omegaHaarSkewOperator_add p L hL,omegaHaarSkewOperator_scale p L hL,omegaHaarSkewOperator_scale p L hL]

theorem r180Skew_fourMode (p : OmegaNode TreeN.zero) (L : R165Endo p) (hL : OmegaHaarSkewOperator p L)
    (A B C D : R174Vector p) (x y s t : R175Scalar) :
    L (r176FourMode p A B C D x y s t)=r176FourMode p (L A) (L B) (L C) (L D) x y s t := by
  unfold r176FourMode
  rw [omegaHaarSkewOperator_add p L hL,r180Skew_frame p L hL,r180Skew_frame p L hL]

theorem r180Skew_zero (p : OmegaNode TreeN.zero) (L : R165Endo p) (hL : OmegaHaarSkewOperator p L) :
    L (omegaHaarCompletion_zero p)=omegaHaarCompletion_zero p := by
  apply omegaHaarCompletion_pair_ext p
  intro U
  rw [omegaHaarSkewOperator_pair_right p L hL,omegaHaarCompletion_pair_zero_right,neg_zero,omegaHaarCompletion_pair_zero_right]

theorem r180Scale_cancel_zero (p : OmegaNode TreeN.zero) (U : R174Vector p) (a k : R175Scalar)
    (hk : k*a=𝟙) (h : omegaHaarCompletion_scale p a U=omegaHaarCompletion_zero p) : U=omegaHaarCompletion_zero p := by
  have he := congrArg (omegaHaarCompletion_scale p k) h
  rw [omegaHaarCompletion_scale_mul,hk,omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zeroVector] at he
  exact he

theorem r180Common_skew_modes (p : OmegaNode TreeN.zero) (P Q R L : R165Endo p)
    (A B C D : R174Vector p) (a z ai zi : R175Scalar)
    (ha : ai*a=𝟙) (hz : zi*z=𝟙)
    (hL : OmegaHaarSkewOperator p L)
    (hP : ∀ V, L (P V)=P (L V)) (hQ : ∀ V, L (Q V)=Q (L V)) (hR : ∀ V, L (R V)=R (L V))
    (hQzero : Q (omegaHaarCompletion_zero p)=omegaHaarCompletion_zero p)
    (hPA : P A=A) (hRD : R D=D)
    (hQA : Q A=omegaHaarCompletion_scale p a B) (hQD : Q D=omegaHaarCompletion_scale p z C)
    (hLA : ∃ k, P (L A)=omegaHaarCompletion_scale p k A)
    (hLD : ∃ k, R (L D)=omegaHaarCompletion_scale p k D) :
    ∀ x y s t, L (r176FourMode p A B C D x y s t)=omegaHaarCompletion_zero p := by
  obtain ⟨k,hk⟩ := hLA
  obtain ⟨j,hj⟩ := hLD
  have h1 : L A=omegaHaarCompletion_zero p := r180Skew_line_zero p L hL A k (calc
    _ = L (P A) := congrArg L hPA.symm
    _ = P (L A) := hP A
    _ = _ := hk)
  have h2 : L D=omegaHaarCompletion_zero p := r180Skew_line_zero p L hL D j (calc
    _ = L (R D) := congrArg L hRD.symm
    _ = R (L D) := hR D
    _ = _ := hj)
  have h3 : L B=omegaHaarCompletion_zero p := by
    have he := hQ A
    rw [hQA,omegaHaarSkewOperator_scale p L hL,h1] at he
    apply r180Scale_cancel_zero p (L B) a ai ha
    exact he.trans hQzero
  have h4 : L C=omegaHaarCompletion_zero p := by
    have he := hQ D
    rw [hQD,omegaHaarSkewOperator_scale p L hL,h2] at he
    exact r180Scale_cancel_zero p (L C) z zi hz (he.trans hQzero)
  intro x y s t
  rw [r180Skew_fourMode p L hL,h1,h2,h3,h4]
  unfold r176FourMode r169Frame
  simp only [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]

theorem r180Reflection_commute_projector (p : OmegaNode TreeN.zero) (P L : R165Endo p)
    (hL : OmegaHaarSkewOperator p L) (hS : r176TwistedSkew p (r165ProjectorReflection p P) L) :
    ∀ U, L (P U)=P (L U) := by
  intro U
  have he := (r176TwistedSkew_iff_commute p _ L hL).mp hS U
  unfold r165ProjectorReflection at he
  rw [omegaHaarSkewOperator_difference p L hL,omegaHaarSkewOperator_scale p L hL] at he
  apply omegaHaarCompletion_pair_ext p
  intro V
  have hh := congrArg (omegaHaarCompletion_pair p V) he
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right] at hh
  have hk := CRing.add_right_cancel hh
  have hj := congrArg (fun x : R175Scalar => TreeR.ofQ (eps (K := QStar) TreeN.one)*x) hk
  rw [← mul_assoc,r165Half_two,one_mul,← mul_assoc,r165Half_two,one_mul] at hj
  exact hj

theorem r180Right_rank_cert :
    polyCheck ((vv i0*(vv i3*vv i5))+( (vv i1*(vv i4*vv i5))+vv i2*vv i5))
      (((vv i0*vv i3+vv i1*vv i4)+vv i2)*vv i5)=true := by decide +kernel

theorem r180Right_rankFormula (p : OmegaNode TreeN.zero) (R : R165Endo p) (hR : R165SelfAdjoint p R)
    (A B C D : R174Vector p) (m h x y s t : R175Scalar)
    (hA : R A=omegaHaarCompletion_zero p) (hB : R B=omegaHaarCompletion_scale p h D)
    (hC : R C=omegaHaarCompletion_scale p m D) (hD : R D=D) :
    R (r176FourMode p A B C D x y s t)=omegaHaarCompletion_scale p ((y*h+s*m)+t) D := by
  rw [r176SelfAdjoint_fourMode p R hR,hA,hB,hC,hD]
  apply omegaHaarCompletion_pair_ext p
  intro V
  unfold r176FourMode
  simp only [omegaHaarCompletion_pair_add_right,r169Frame_pair_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add]
  exact polyCheck_sound (lookup [y,s,t,h,m,omegaHaarCompletion_pair p V D]) r180Right_rank_cert

theorem r180Marked_common_skew_zero (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hl : TreeN.PathLT TreeN.zero (countL es)) (L : R165Endo p) :
    let w := omegaStep TreeN.zero v c
    let x := omegaStep TreeN.zero w d
    let P := r164MarkedShellProjector p v cs
    let Q := r164MarkedShellProjector p w ds
    let R := r164MarkedShellProjector p x es
    let A := r165ShellMode p v c cs
    let B := Q (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let D := R (r163EdgeUnit p (w,d))
    OmegaHaarSkewOperator p L →
    r176TwistedSkew p (r165ProjectorReflection p P) L →
    r176TwistedSkew p (r165ProjectorReflection p Q) L →
    r176TwistedSkew p (r165ProjectorReflection p R) L →
    (∃ a b s t, L A=r176FourMode p A B C D a b s t) →
    (∃ a b s t, L D=r176FourMode p A B C D a b s t) →
    ∀ a b s t, L (r176FourMode p A B C D a b s t)=omegaHaarCompletion_zero p := by
  dsimp only
  intro hL hP hQ hR hLA hLD
  obtain ⟨hPA,hPB,hPC,hPD⟩ := r176OuterProjection_actions p v c d cs ds es hc hd he hm
  obtain ⟨hQA,_,_,hQD⟩ := r176MiddleProjection_actions p v c d cs ds es hc hd he hv
  obtain ⟨hRA,hRB,hRC,hRD⟩ := r176RightProjection_actions p v c d cs ds es hc hd he hm
  refine r180Common_skew_modes p _ _ _ L _ _ _ _ _ _
    (r168MarkedWeightInverse cs) (r168MarkedWeightInverse es)
    (r168MarkedWeightInverse_spec cs hb) (r168MarkedWeightInverse_spec es hl) hL
    (r180Reflection_commute_projector p _ L hL hP)
    (r180Reflection_commute_projector p _ L hL hQ)
    (r180Reflection_commute_projector p _ L hL hR)
    (r165SelfAdjoint_zero p _ (r164MarkedShellProjector_selfAdjoint p _ ds)) hPA hRD hQA hQD ?_ ?_
  · obtain ⟨a,b,s,t,h⟩ := hLA
    rw [h]
    exact ⟨_,r176Outer_rankFormula p _ (r164MarkedShellProjector_selfAdjoint p v cs)
      _ _ _ _ _ _ a b s t hPA hPB hPC hPD⟩
  · obtain ⟨a,b,s,t,h⟩ := hLD
    rw [h]
    exact ⟨_,r180Right_rankFormula p _ (r164MarkedShellProjector_selfAdjoint p _ es)
      _ _ _ _ _ _ a b s t hRA hRB hRC hRD⟩

end Rootless
end LocalStar
