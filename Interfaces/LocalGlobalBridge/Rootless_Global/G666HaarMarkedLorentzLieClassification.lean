import Rootless_Global.G665HaarLorentzFrameAdaptation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r177LineImage (p : OmegaNode TreeN.zero) (P : R165Endo p) (A U : R174Vector p) : Prop :=
  ∃ k : R175Scalar, P U=omegaHaarCompletion_scale p k A

theorem r177Line_scale (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A U : R174Vector p) (s : R175Scalar) (h : r177LineImage p P A U) :
    r177LineImage p P A (omegaHaarCompletion_scale p s U) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨s*k,?_⟩
  rw [r165SelfAdjoint_scale p P hP,hk,omegaHaarCompletion_scale_mul]

theorem r177Line_difference (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A U V : R174Vector p) (hU : r177LineImage p P A U) (hV : r177LineImage p P A V) :
    r177LineImage p P A (omegaHaarCompletion_difference p U V) := by
  obtain ⟨q,hq⟩ := hU
  obtain ⟨s,hs⟩ := hV
  refine ⟨q + -s,?_⟩
  rw [r165SelfAdjoint_difference p P hP,hq,hs]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,right_distrib,neg_mul]

theorem r177Line_frame (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A U V : R174Vector p) (x y : R175Scalar) (hU : r177LineImage p P A U)
    (hV : r177LineImage p P A V) : r177LineImage p P A (r169Frame p U V x y) := by
  obtain ⟨q,hq⟩ := hU
  obtain ⟨s,hs⟩ := hV
  refine ⟨x*q+y*s,?_⟩
  rw [r176SelfAdjoint_frame p P hP,hq,hs]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [r169Frame_pair_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,right_distrib,← mul_assoc,← mul_assoc]

theorem r177Recover_tail (p : OmegaNode TreeN.zero) (A C : R174Vector p) (r s i : R175Scalar)
    (hi : i*s=𝟙) : omegaHaarCompletion_scale p i (r168Residual p (r169Frame p A C r s) A r)=C := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_scale_right,r168Residual_right_pair,r169Frame_pair_right,
    add_comm (r*omegaHaarCompletion_pair p V A),add_assoc,add_neg_cancel,add_zero,← mul_assoc,hi,one_mul]

theorem r177Line_tail (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A U V : R174Vector p) (x y : R175Scalar) (hy : 𝟘 < y)
    (hU : r177LineImage p P A U) (hF : r177LineImage p P A (r169Frame p U V x y)) :
    r177LineImage p P A V := by
  obtain ⟨i,hi⟩ := r177Positive_leftInverse y hy
  have h := r177Line_scale p P hP A _ i
    (r177Line_difference p P hP A _ _ hF (r177Line_scale p P hP A U x hU))
  change r177LineImage p P A (omegaHaarCompletion_scale p i (r168Residual p (r169Frame p U V x y) U x)) at h
  rw [r177Recover_tail p U V x y i hi] at h
  exact h

theorem r177Line_orthogonal_kernel (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A W U : R174Vector p) (hW : P W=W) (hn : omegaHaarCompletion_pair p A W≠𝟘)
    (ho : omegaHaarCompletion_pair p U W=𝟘) (hL : r177LineImage p P A U) : P U=omegaHaarCompletion_zero p := by
  obtain ⟨k,hk⟩ := hL
  have h0 : k*omegaHaarCompletion_pair p A W=𝟘 := by
    rw [← omegaHaarCompletion_pair_scale_left,← hk,hP U W,hW,ho]
  have he : omegaHaarCompletion_pair p A W*k=omegaHaarCompletion_pair p A W*𝟘 := by
    rw [mul_comm (omegaHaarCompletion_pair p A W) k,h0,mul_zero]
  rw [hk,TreeR.mul_left_cancel_of_ne hn he,omegaHaarCompletion_scale_zero]

theorem r177Recover_scaled_source (p : OmegaNode TreeN.zero) (A B : R174Vector p) (a q r s i j : R175Scalar)
    (hi : i*r=𝟙) (hj : j*s=𝟙) :
    r169Frame p (omegaHaarCompletion_scale p r B) (omegaHaarCompletion_scale p s (r168Residual p A B a))
      ((q*a)*i) (q*j)=omegaHaarCompletion_scale p q A := by
  unfold r169Frame
  rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
  have h1 : ((q*a)*i)*r=q*a := by rw [mul_assoc,hi,mul_one]
  have h2 : (q*j)*s=q := by rw [mul_assoc,hj,mul_one]
  rw [h1,h2]
  apply omegaHaarCompletion_pair_ext p
  intro V
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,r168Residual_right_pair,
    left_distrib,mul_neg,← mul_assoc,← add_assoc,add_comm ((q*a)*omegaHaarCompletion_pair p V B),
    add_assoc,add_neg_cancel,add_zero]

theorem r177MarkedLeft_lineModes (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hm : InL d ds) :
    let w := omegaStep TreeN.zero v c
    let P := r164MarkedShellProjector p v cs
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let D := r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))
    let X := r168Residual p A B (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p D C (𝟙 + -r164MarkedShellReciprocal es)
    P A=A ∧ r177LineImage p P A B ∧ r177LineImage p P A X ∧ r177LineImage p P A C ∧ r177LineImage p P A Y := by
  dsimp only
  let P := r164MarkedShellProjector p v cs
  let A := r165ShellMode p v c cs
  have hP : R165SelfAdjoint p P := r164MarkedShellProjector_selfAdjoint p v cs
  obtain ⟨hA,hB,hC,hD⟩ := r176OuterProjection_actions p v c d cs ds es hc hd he hm
  have hLA : r177LineImage p P A A := ⟨𝟙,hA.trans (omegaHaarCompletion_scale_one p A).symm⟩
  have hLB : r177LineImage p P A (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) := ⟨_,hB⟩
  have hLC : r177LineImage p P A (r165ShellMode p (omegaStep TreeN.zero v c) d ds) := ⟨_,hC⟩
  have hLD : r177LineImage p P A (r164MarkedShellProjector p (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es
    (r163EdgeUnit p (omegaStep TreeN.zero v c,d))) := ⟨𝟘,hD.trans (omegaHaarCompletion_scale_zero p A).symm⟩
  exact ⟨hA,hLB,r177Line_difference p P hP A _ _ hLA (r177Line_scale p P hP A _ _ hLB),hLC,
    r177Line_difference p P hP A _ _ hLD (r177Line_scale p P hP A _ _ hLC)⟩

theorem r177MarkedLeftLorentz_classification (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es)) (hmore : TreeN.PathLT TreeN.one (countL ds)) :
    let w := omegaStep TreeN.zero v c
    let P := r164MarkedShellProjector p v cs
    let S := r165ProjectorReflection p P
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let X := r168Residual p A B (𝟙 + -r164MarkedShellReciprocal cs)
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) C
      (𝟙 + -r164MarkedShellReciprocal es)
    ∃ r s t : R175Scalar, ∃ G : R175Frame p, ∃ j k l n u v' : R175Scalar,
      let L := r177SignBiv r177LorentzSigns r175E12
      let M := r177SignBiv r177LorentzSigns (r175Wedge ⟨u*j,-(v'*j),l,𝟘⟩ ⟨v'*k,u*k,𝟘,n⟩)
      (∀ U, r177SignedAction p G r177LorentzSigns L U=
        S (r175SimpleAction p (omegaHaarCompletion_scale p r B) (omegaHaarCompletion_scale p s X) U)) ∧
      (∀ U, r177SignedAction p G r177LorentzSigns M U=
        S (r175SimpleAction p (omegaHaarCompletion_scale p r C) (omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t Y)) U)) ∧
      (∀ T, r177Generated r177LorentzSigns L M T) := by
  dsimp only
  obtain ⟨r,s,t,hr,hs,_,F,j,k,l,n,_,_,_,_,hjp,hkp,hlp,hnp,hB,hX,hC,hY⟩ :=
    r177Marked_principalChart_exists p v c d cs ds es hc hd he hv hm hb hmid hlast
      (r175FirstGap_positive ds hmid hmore) (r175SecondGap_positive cs ds es hb hlast)
  let P := r164MarkedShellProjector p v cs
  let A := r165ShellMode p v c cs
  let a := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal cs
  have hP : R165SelfAdjoint p P := r164MarkedShellProjector_selfAdjoint p v cs
  obtain ⟨hA,hLB,hLX,hLC,hLY⟩ := r177MarkedLeft_lineModes p v c d cs ds es hc hd he hm
  have hF1 : r177LineImage p P A F.a := by
    rw [hB]
    exact r177Line_scale p P hP A _ _ hLB
  have hF2 : r177LineImage p P A F.b := by
    rw [hX]
    exact r177Line_scale p P hP A _ _ hLX
  have hF3 : r177LineImage p P A F.c := by
    apply r177Line_tail p P hP A F.a F.c j l hlp hF1
    rw [← r177Embed_13 p F j l,← hC]
    exact r177Line_scale p P hP A _ _ hLC
  have hF4 : r177LineImage p P A F.d := by
    apply r177Line_tail p P hP A F.b F.d k n hnp hF2
    rw [← r177Embed_24 p F k n,← hY,← r177Scale_negOne p _]
    exact r177Line_scale p P hP A _ _ (r177Line_scale p P hP A _ _ hLY)
  obtain ⟨q,hq,hqn⟩ := r174NormalizeWeight_exists cs hb
  obtain ⟨ri,hri⟩ := r177Positive_leftInverse r hr
  obtain ⟨si,hsi⟩ := r177Positive_leftInverse s hs
  let u := (q*a)*ri
  let v' := q*si
  have hAl : r169Frame p F.a F.b u v'=omegaHaarCompletion_scale p q A := by
    rw [hB,hX]
    exact r177Recover_scaled_source p _ _ a q r s ri si hri hsi
  obtain ⟨hAA,_,_⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  have hnorm : omegaHaarCompletion_pair p (omegaHaarCompletion_scale p q A) (omegaHaarCompletion_scale p q A)=𝟙 := by
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hAA,← mul_assoc,hqn]
  have hu : u*u+v'*v'=𝟙 := by
    rw [← hAl,r169Frame_pair p F.a F.b 𝟙 𝟙 F.ab.1 F.ab.2.1 F.ab.2.2,one_mul,one_mul] at hnorm
    exact hnorm
  let G := r177RotateFrame p F u v' hu
  have hgA : G.a=omegaHaarCompletion_scale p q A := hAl
  have hg1 : P G.a=G.a := by
    rw [hgA,r165SelfAdjoint_scale p P hP]
    exact congrArg (omegaHaarCompletion_scale p q) hA
  have hng : omegaHaarCompletion_pair p A G.a≠𝟘 := by
    rw [hgA,omegaHaarCompletion_pair_scale_right,hAA]
    exact TreeR.mul_ne_zero' (r171Positive_ne_zero q hq) (r171MarkedWeight_ne_zero cs hb)
  have hg2 : P G.b=omegaHaarCompletion_zero p :=
    r177Line_orthogonal_kernel p P hP A G.a G.b hg1 hng G.ab.2.2
      (r177Line_frame p P hP A F.a F.b (-v') u hF1 hF2)
  have hg3 : P G.c=omegaHaarCompletion_zero p :=
    r177Line_orthogonal_kernel p P hP A G.a G.c hg1 hng
      ((omegaHaarCompletion_pair_comm p G.c G.a).trans G.ac) hF3
  have hg4 : P G.d=omegaHaarCompletion_zero p :=
    r177Line_orthogonal_kernel p P hP A G.a G.d hg1 hng
      ((omegaHaarCompletion_pair_comm p G.d G.a).trans G.ad) hF4
  obtain ⟨hL,hM,hgen⟩ := r177Lorentz_adapted_frame_classification p F P hP u v' j k l n hu
    hjp hkp hlp hnp hg1 hg2 hg3 hg4
  refine ⟨r,s,t,G,j,k,l,n,u,v',?_,?_,hgen⟩
  · intro U
    rw [hL U,← r175FirstWedge,r175SimpleAction_bridge,r175Frame_coordinates_first,r175Frame_coordinates_second,hB,hX]
  · intro U
    rw [hM U,← r175SecondWedge,r175SimpleAction_bridge,← hC,← hY]

end Rootless
end LocalStar
