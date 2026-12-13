import Rootless_Global.G663HaarSignedFrameReflection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r177Marked_principalChart_exists (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es))
    (hg1 : 𝟘 < r175FirstGapQ ds) (hg2 : 𝟘 < r175SecondGapQ cs ds es) :
    let w := omegaStep TreeN.zero v c
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let X := r168Residual p (r165ShellMode p v c cs) B a
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) C z
    ∃ r s t : R175Scalar, 𝟘 < r ∧ 𝟘 < s ∧ 𝟘 < t ∧
      ∃ F : R175Frame p, ∃ j k l n : R175Scalar,
        j=TreeR.ofQ (r175FirstCrossQ ds) ∧ k*k=TreeR.ofQ (r175SecondSquareQ cs ds es) ∧
        l*l=𝟙 + -(j*j) ∧ n*n=𝟙 + -(k*k) ∧
        𝟘 < j ∧ 𝟘 < k ∧ 𝟘 < l ∧ 𝟘 < n ∧
        F.a=omegaHaarCompletion_scale p r B ∧ F.b=omegaHaarCompletion_scale p s X ∧
        omegaHaarCompletion_scale p r C=r175Embed p F ⟨j,𝟘,l,𝟘⟩ ∧
        omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t Y)=r175Embed p F ⟨𝟘,k,𝟘,n⟩ := by
  dsimp only
  obtain ⟨r,s,t,hr,hs,ht,hE,hF,h1,h2,h3,h4,hn,hsn,htn⟩ :=
    r175Marked_normalized_cross p v c d cs ds es hc hd he hv hm hb hmid hlast
  let j := (r*r)*r164MarkedShellReciprocal ds
  let k := s*t*((𝟙 + -r164MarkedShellReciprocal cs)*(r164MarkedShellReciprocal ds*(𝟙 + -r164MarkedShellReciprocal es)))
  have hj := r175FirstCross_real ds r hmid hn
  have hk := r175SecondCross_square cs ds es s t hb hlast hsn htn
  change j=TreeR.ofQ (r175FirstCrossQ ds) at hj
  change (-k)*(-k)=TreeR.ofQ (r175SecondSquareQ cs ds es) at hk
  rw [neg_mul_neg] at hk
  have hg1' : 𝟙 + -(j*j)=TreeR.ofQ (r175FirstGapQ ds) := by
    rw [hj,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_one (K := QStar),← TreeR.ofQ_add]
    rfl
  have hg2' : 𝟙 + -(k*k)=TreeR.ofQ (r175SecondGapQ cs ds es) := by
    rw [hk,← TreeR.ofQ_neg,← TreeR.ofQ_one (K := QStar),← TreeR.ofQ_add]
    rfl
  obtain ⟨l,hlp,hl⟩ := r172PositiveQ_normalizer 𝟙 (r175FirstGapQ ds) (zero_lt_one (K := QStar)) hg1
  obtain ⟨n,hnp,hh⟩ := r172PositiveQ_normalizer 𝟙 (r175SecondGapQ cs ds es) (zero_lt_one (K := QStar)) hg2
  rw [TreeR.ofQ_one,← hg1'] at hl
  rw [TreeR.ofQ_one,← hg2'] at hh
  let w0 := omegaStep TreeN.zero v c
  let C := omegaHaarCompletion_scale p r (r165ShellMode p w0 d ds)
  let Y := omegaHaarCompletion_scale p t (r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w0 d) es
    (r163EdgeUnit p (w0,d))) (r165ShellMode p w0 d ds) (𝟙 + -r164MarkedShellReciprocal es))
  have hF' : r170OrthonormalFrame p C (omegaHaarCompletion_neg p Y) := by
    refine ⟨hF.1,?_,?_⟩
    · rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg]
      exact hF.2.1
    · rw [omegaHaarCompletion_pair_neg_left,hF.2.2,neg_zero]
  let B := r164MarkedShellProjector p w0 ds (r163EdgeUnit p (v,c))
  let X := omegaHaarCompletion_scale p s (r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs))
  have h2' : omegaHaarCompletion_pair p X (omegaHaarCompletion_neg p Y)=k := by
    rw [omegaHaarCompletion_pair_neg_right,h2,neg_neg]
  have h4' : omegaHaarCompletion_pair p (omegaHaarCompletion_scale p r B) (omegaHaarCompletion_neg p Y)=𝟘 := by
    rw [omegaHaarCompletion_pair_neg_right,h4,neg_zero]
  obtain ⟨F,hA,hB,hC,hD⟩ := r175OrthoFrame_from_cross p (omegaHaarCompletion_scale p r B) X C (omegaHaarCompletion_neg p Y) j k l n hE hF' h1 h2' h4' h3 hl hh
  have hjp : 𝟘 < j := by
    unfold j r164MarkedShellReciprocal
    exact TreeR.mul_pos (TreeR.mul_pos hr hr) (TreeR.ofQ_lt_ofQ (inv_pos (natCast_pos (K := QStar) (TreeN.zero_lt_succ _))))
  have hkp : 𝟘 < k := by
    unfold k
    rw [r168MarkedWeight_real cs,r168MarkedWeight_real es]
    unfold r164MarkedShellReciprocal
    exact TreeR.mul_pos (TreeR.mul_pos hs ht) (TreeR.mul_pos
      (TreeR.ofQ_lt_ofQ (r168WeightQ_pos _ hb))
      (TreeR.mul_pos (TreeR.ofQ_lt_ofQ (inv_pos (natCast_pos (K := QStar) (TreeN.zero_lt_succ _))))
        (TreeR.ofQ_lt_ofQ (r168WeightQ_pos _ hlast))))
  have hgp : 𝟘 < (𝟙 : R175Scalar)+ -(j*j) := by rw [hg1']; exact TreeR.ofQ_lt_ofQ hg1
  have hgq : 𝟘 < (𝟙 : R175Scalar)+ -(k*k) := by rw [hg2']; exact TreeR.ofQ_lt_ofQ hg2
  refine ⟨r,s,t,hr,hs,ht,F,j,k,l*(𝟙 + -(j*j)),n*(𝟙 + -(k*k)),hj,hk,?_,?_,hjp,hkp,
    TreeR.mul_pos hlp hgp,TreeR.mul_pos hnp hgq,hA,hB,hC,hD⟩
  · exact r175Normalizer_complement_square l _ hl
  · exact r175Normalizer_complement_square n _ hh


theorem r177MarkedMiddle_modes (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) :
    let w := omegaStep TreeN.zero v c
    let Q := r164MarkedShellProjector p w ds
    let B := Q (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) C
      (𝟙 + -r164MarkedShellReciprocal es)
    Q B=B ∧ Q X=omegaHaarCompletion_zero p ∧ Q C=C ∧ Q Y=omegaHaarCompletion_zero p := by
  dsimp only
  have hQ : R165SelfAdjoint p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) := r164MarkedShellProjector_selfAdjoint p _ ds
  obtain ⟨hA,hB,hC,hD⟩ := r176MiddleProjection_actions p v c d cs ds es hc hd he hv
  refine ⟨hB,?_,hC,?_⟩
  · unfold r168Residual
    rw [r165SelfAdjoint_difference p _ hQ,r165SelfAdjoint_scale p _ hQ,hA,hB]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  · unfold r168Residual
    rw [r165SelfAdjoint_difference p _ hQ,r165SelfAdjoint_scale p _ hQ,hD,hC]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem r177MarkedSplit_classification (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es)) (hmore : TreeN.PathLT TreeN.one (countL ds)) :
    let w := omegaStep TreeN.zero v c
    let Q := r164MarkedShellProjector p w ds
    let S := r165ProjectorReflection p Q
    let a := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal cs
    let m := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal ds
    let z := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal es
    let B := Q (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let X := r168Residual p (r165ShellMode p v c cs) B a
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) C z
    ∃ r s t : R175Scalar, ∃ F : R175Frame p, ∃ j k l n : R175Scalar,
      let L := r177SignBiv r177SplitSigns r175E12
      let M := r177SignBiv r177SplitSigns (r175Second (j*k) (j*n) (-(l*k)) (l*n))
      (∀ U, r177SignedAction p F r177SplitSigns L U =
        S (r175SimpleAction p (omegaHaarCompletion_scale p r B) (omegaHaarCompletion_scale p s X) U)) ∧
      (∀ U, r177SignedAction p F r177SplitSigns M U =
        S (r175SimpleAction p (omegaHaarCompletion_scale p r C) (omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t Y)) U)) ∧
      (a*m+m*z=𝟙 → ∀ T, r177Generated r177SplitSigns L M T ↔ r177SplitMember T) ∧
      (a*m+m*z≠𝟙 → ∀ T, r177Generated r177SplitSigns L M T) := by
  dsimp only
  obtain ⟨r,s,t,_,_,_,F,j,k,l,n,hj,hk,hl,hn,hjp,hkp,hlp,hnp,hA,hX,hC,hY⟩ :=
    r177Marked_principalChart_exists p v c d cs ds es hc hd he hv hm hb hmid hlast
      (r175FirstGap_positive ds hmid hmore) (r175SecondGap_positive cs ds es hb hlast)
  have hQ : R165SelfAdjoint p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) := r164MarkedShellProjector_selfAdjoint p _ ds
  obtain ⟨hQB,hQX,hQC,hQY⟩ := r177MarkedMiddle_modes p v c d cs ds es hc hd he hv
  have h1 : (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) F.a=F.a := by
    rw [hA,r165SelfAdjoint_scale p _ hQ,hQB]
  have h2 : (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) F.b=omegaHaarCompletion_zero p := by
    rw [hX,r165SelfAdjoint_scale p _ hQ,hQX,omegaHaarCompletion_scale_zeroVector]
  have h3 : (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) F.c=F.c := by
    apply r177Fixed_tail p _ hQ F.a F.c j l (r171Positive_ne_zero l hlp) h1
    rw [← r177Embed_13 p F j l,← hC,r165SelfAdjoint_scale p _ hQ,hQC]
  have h4 : (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) F.d=omegaHaarCompletion_zero p := by
    apply r177Kernel_tail p _ hQ F.b F.d k n (r171Positive_ne_zero n hnp) h2
    rw [← r177Embed_24 p F k n,← hY,← r177Scale_negOne p _,
      r165SelfAdjoint_scale p _ hQ,r165SelfAdjoint_scale p _ hQ,hQY,omegaHaarCompletion_scale_zeroVector,
      omegaHaarCompletion_scale_zeroVector]
  refine ⟨r,s,t,F,j,k,l,n,?_,?_,?_,?_⟩
  · intro U
    rw [r177Split_action_eq p F _ hQ h1 h2 h3 h4,← r175FirstWedge,
      r175SimpleAction_bridge,r175Frame_coordinates_first,r175Frame_coordinates_second,hA,hX]
  · intro U
    rw [r177Split_action_eq p F _ hQ h1 h2 h3 h4,← r175SecondWedge,
      r175SimpleAction_bridge,← hC,← hY]
  · intro hh T
    have hcrit := r176Marked_cross_criterion cs ds es j k hb hmid hlast hj hk
    dsimp only at hcrit
    exact (r177Split_twistedPair_classification j k l n hjp hkp hlp hnp hl hn T).1 (hcrit.mpr hh)
  · intro hh T
    have hcrit := r176Marked_cross_criterion cs ds es j k hb hmid hlast hj hk
    dsimp only at hcrit
    have hj2 : j*j=TreeR.ofQ (r175FirstCrossQ ds*r175FirstCrossQ ds) := by rw [hj,TreeR.ofQ_mul]
    have hne : r175FirstCrossQ ds*r175FirstCrossQ ds≠r175SecondSquareQ cs ds es := by
      intro h
      apply hh
      apply hcrit.mp
      rw [hj2,hk,h]
    have ha : TreeR.RApart (j*j + -(k*k)) 𝟘 := by
      rw [hj2,hk]
      exact r176QDifference_apart _ _ hne
    exact (r177Split_twistedPair_classification j k l n hjp hkp hlp hnp hl hn T).2 ha

end Rootless
end LocalStar
