import Rootless_Global.G654HaarTwistedSkewComparison

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r176ThreeMember (B : r175Biv) : Prop := B.b13=𝟘 ∧ B.b23=𝟘 ∧ B.b34=𝟘

theorem r176Three_closed : r175Closed r176ThreeMember := by
  constructor
  · intro B C hB hC
    change B.b13+C.b13=𝟘 ∧ B.b23+C.b23=𝟘 ∧ B.b34+C.b34=𝟘
    rw [hB.1,hB.2.1,hB.2.2,hC.1,hC.2.1,hC.2.2,add_zero]
    exact ⟨rfl,rfl,rfl⟩
  · intro k B hB
    change k*B.b13=𝟘 ∧ k*B.b23=𝟘 ∧ k*B.b34=𝟘
    rw [hB.1,hB.2.1,hB.2.2,mul_zero]
    exact ⟨rfl,rfl,rfl⟩
  · intro B hB
    change -B.b13=𝟘 ∧ -B.b23=𝟘 ∧ -B.b34=𝟘
    rw [hB.1,hB.2.1,hB.2.2,neg_zero]
    exact ⟨rfl,rfl,rfl⟩
  · intro B C hB hC
    unfold r176ThreeMember r175Bracket
    refine ⟨?_,?_,?_⟩ <;> simp only [Cliff.bbrG,hB.1,hB.2.1,hB.2.2,hC.1,hC.2.1,hC.2.2,
      zero_mul,mul_zero,neg_zero,add_zero]

theorem r176Three_second_split (t w : R175Scalar) :
    Cliff.addB (r175Second t w 𝟘 𝟘) (Cliff.negB (Cliff.smulB t r175E12))=Cliff.smulB w r175E14 := by
  apply Cliff.biv_ext <;> simp only [Cliff.addB,Cliff.negB,Cliff.smulB,r175Second,r175E12,r175E14,
    mul_one,mul_zero,neg_zero,add_zero,add_neg_cancel]

theorem r176Three_bracket : r175Bracket r175E14 r175E12=r175E24 := by
  apply Cliff.biv_ext <;> simp only [r175Bracket,Cliff.bbrG,r175E14,r175E12,r175E24,
    mul_one,mul_zero,neg_zero,add_zero]

theorem r176Three_span (S : r175Biv → Prop) (hS : r175Closed S)
    (h12 : S r175E12) (h14 : S r175E14) (h24 : S r175E24)
    (B : r175Biv) (hB : r176ThreeMember B) : S B := by
  have h := hS.plus _ _ (hS.plus _ _ (hS.scale B.b12 _ h12) (hS.scale B.b14 _ h14)) (hS.scale B.b24 _ h24)
  have he : Cliff.addB (Cliff.addB (Cliff.smulB B.b12 r175E12) (Cliff.smulB B.b14 r175E14))
      (Cliff.smulB B.b24 r175E24)=B := by
    apply Cliff.biv_ext <;> simp only [Cliff.addB,Cliff.smulB,r175E12,r175E14,r175E24,
      mul_one,mul_zero,add_zero,zero_add,hB.1,hB.2.1,hB.2.2]
  rw [he] at h
  exact h

theorem r176Generated_unary (t w : R175Scalar) (hw : 𝟘 < w) (B : r175Biv) :
    r176Generated r175E12 (r175Second t w 𝟘 𝟘) B ↔ r176ThreeMember B := by
  constructor
  · intro h
    exact h r176ThreeMember r176Three_closed ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩
  · intro hB S hS h12 hM
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x:=w) (Or.inr hw)
    have hh := hS.plus _ _ hM (hS.minus _ (hS.scale t _ h12))
    rw [r176Three_second_split] at hh
    have h14 := r175Closed_cancelScale S hS i w r175E14 ((mul_comm _ _).trans hi) hh
    have h24 := hS.bracket _ _ h14 h12
    rw [r176Three_bracket] at h24
    exact r176Three_span S hS h12 h14 h24 B hB

theorem r176Unit_equal_of_pair_one (p : OmegaNode TreeN.zero) (A C : R174Vector p)
    (ha : omegaHaarCompletion_pair p A A=𝟙) (hc : omegaHaarCompletion_pair p C C=𝟙)
    (h : omegaHaarCompletion_pair p A C=𝟙) : A=C := by
  let D := omegaHaarCompletion_difference p A C
  have hd : omegaHaarCompletion_pair p D D=𝟘 := by
    unfold D
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right,ha,h,(omegaHaarCompletion_pair_comm p C A).trans h,hc,
      add_neg_cancel]
  have hp := (omegaHaarCompletion_pair_self_zero p D).mp hd
  have hz : D=omegaHaarCompletion_zero p := by
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_zero_pinned]
    exact hp
  exact (omegaHaarCompletion_difference_zero_iff p A C).mp hz

theorem r176Marked_unary_common (p v : OmegaNode TreeN.zero) (c d : TreeN) (ds : List TreeN)
    (hd : NodupL ds) (hm : InL d ds) (hcount : countL ds=TreeN.one)
    (hm' : TreeN.PathLT TreeN.zero (countL ds)) (r : R175Scalar)
    (hr : (r*r)*(𝟙 + -r164MarkedShellReciprocal ds)=𝟙) :
    let w := omegaStep TreeN.zero v c
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    omegaHaarCompletion_scale p r B=omegaHaarCompletion_scale p r C := by
  dsimp only
  have hB := r167MarkedShell_mode_pair_self p (omegaStep TreeN.zero v c) ds hd (v,c) (r167MarkedShell_incoming_mem v c ds)
  have hC := r167MarkedShell_mode_pair_self p (omegaStep TreeN.zero v c) ds hd (omegaStep TreeN.zero v c,d)
    (r167MarkedShell_outgoing_mem (omegaStep TreeN.zero v c) d ds hm)
  have hBC := r167MiddleShell_modes_pair p v c d ds hd hm
  apply r176Unit_equal_of_pair_one p
  · rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hB,← mul_assoc,hr]
  · unfold r165ShellMode
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hC,← mul_assoc,hr]
  · unfold r165ShellMode
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hBC,← mul_assoc,
      r175FirstCross_real ds r hm' hr,r175FirstCross_count ds hm',hcount,natCast_one,inv_one,TreeR.ofQ_one]


theorem r176Unary_three_frame (p : OmegaNode TreeN.zero) (A B D : R174Vector p) (t k : R175Scalar)
    (hE : r170OrthonormalFrame p A B) (hF : r170OrthonormalFrame p A D)
    (ht : omegaHaarCompletion_pair p B D=t) (hk : (k*k)*(𝟙 + -(t*t))=𝟙) :
    let G := r175UnitResidual p D B t k
    r170OrthonormalFrame p B G ∧ omegaHaarCompletion_pair p G A=𝟘 ∧
      D=r169Frame p B G t (k*(𝟙 + -(t*t))) := by
  dsimp only
  have hDB := (omegaHaarCompletion_pair_comm p D B).trans ht
  have hnorm := r175UnitResidual_norm p D B t k hF.2.1 hE.2.1 hDB hk
  have hGB : omegaHaarCompletion_pair p (r175UnitResidual p D B t k) B=𝟘 := by
    rw [r175UnitResidual_pair,hDB,hE.2.1,mul_one,add_neg_cancel,mul_zero]
  have hGA : omegaHaarCompletion_pair p (r175UnitResidual p D B t k) A=𝟘 := by
    rw [r175UnitResidual_pair,hF.2.2,hE.2.2,mul_zero,neg_zero,add_zero,mul_zero]
  have hs : (k*(𝟙 + -(t*t)))*k=𝟙 := by
    rw [mul_right_comm k (𝟙 + -(t*t)) k,hk]
  exact ⟨⟨hE.2.1,hnorm,hGB⟩,hGA,(r175UnitResidual_recover p D B t k _ hs).symm⟩

theorem r176Marked_unary_threeFrame_exists (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es)) (hcount : countL ds=TreeN.one) :
    let w := omegaStep TreeN.zero v c
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let X := r168Residual p (r165ShellMode p v c cs) B a
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) C z
    ∃ r s t : R175Scalar, 𝟘 < r ∧ 𝟘 < s ∧ 𝟘 < t ∧
      let B' := omegaHaarCompletion_scale p r B
      let X' := omegaHaarCompletion_scale p s X
      let C' := omegaHaarCompletion_scale p r C
      let Y' := omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t Y)
      B'=C' ∧ r170OrthonormalFrame p B' X' ∧
      ∃ k l : R175Scalar, ∃ G : R174Vector p,
        r170OrthonormalFrame p X' G ∧ omegaHaarCompletion_pair p G B'=𝟘 ∧
        Y'=r169Frame p X' G k l ∧ 𝟘 < l ∧
        (∀ L, r176Generated r175E12 (r175Second k l 𝟘 𝟘) L ↔ r176ThreeMember L) := by
  dsimp only
  obtain ⟨r,s,t,hr,hs,ht,hE,hF,_,h2,_,_,hrn,hsn,htn⟩ :=
    r175Marked_normalized_cross p v c d cs ds es hc hd he hv hm hb hmid hlast
  let w := omegaStep TreeN.zero v c
  let B := omegaHaarCompletion_scale p r (r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c)))
  let C := omegaHaarCompletion_scale p r (r165ShellMode p w d ds)
  let X := omegaHaarCompletion_scale p s (r168Residual p (r165ShellMode p v c cs)
      (r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))) (𝟙 + -r164MarkedShellReciprocal cs))
  let Y := omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t (r168Residual p
      (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d)))
      (r165ShellMode p w d ds) (𝟙 + -r164MarkedShellReciprocal es)))
  have hBC : B=C := r176Marked_unary_common p v c d ds hd hm hcount hmid r hrn
  let k := s*t*((𝟙 + -r164MarkedShellReciprocal cs)*
    (r164MarkedShellReciprocal ds*(𝟙 + -r164MarkedShellReciprocal es)))
  have hXY : omegaHaarCompletion_pair p X Y=k := by
    unfold Y X
    rw [omegaHaarCompletion_pair_neg_right,h2,neg_neg]
  have hF' : r170OrthonormalFrame p B Y := by
    rw [hBC]
    refine ⟨hF.1,?_,?_⟩
    · unfold Y
      rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg]
      exact hF.2.1
    · unfold Y
      rw [omegaHaarCompletion_pair_neg_left,hF.2.2,neg_zero]
  have hk := r175SecondCross_square cs ds es s t hb hlast hsn htn
  change (-k)*(-k)=TreeR.ofQ (r175SecondSquareQ cs ds es) at hk
  rw [neg_mul_neg] at hk
  have hg : 𝟙 + -(k*k)=TreeR.ofQ (r175SecondGapQ cs ds es) := by
    rw [hk,← TreeR.ofQ_neg,← TreeR.ofQ_one (K := QStar),← TreeR.ofQ_add]
    rfl
  have hgq := r175SecondGap_positive cs ds es hb hlast
  obtain ⟨i,hi,hin⟩ := r172PositiveQ_normalizer 𝟙 (r175SecondGapQ cs ds es) (zero_lt_one (K := QStar)) hgq
  rw [TreeR.ofQ_one,← hg] at hin
  obtain ⟨hXG,hGA,hY⟩ := r176Unary_three_frame p B X Y k i hE hF' hXY hin
  have hl : 𝟘 < i*(𝟙 + -(k*k)) := TreeR.mul_pos hi (by rw [hg]; exact TreeR.ofQ_lt_ofQ hgq)
  exact ⟨r,s,t,hr,hs,ht,hBC,hE,k,i*(𝟙 + -(k*k)),r175UnitResidual p Y X k i,
    hXG,hGA,hY,hl,fun L => r176Generated_unary _ _ hl L⟩

end Rootless
end LocalStar
