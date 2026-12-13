import Rootless_Global.G660HaarSignedLieGeneration

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r177Lorentz_mixed_cert : Cliff.checkB
    (r177LPEBracket (r175PEE12) (r177LPEBracket (r175PEE12) (r177Full (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5))))
    (r177Mixed PE.zero (vv i1) (vv i2) (vv i3) (vv i4))=true := by decide +kernel

theorem r177Lorentz_mixed (a b c d e f : R175Scalar) :
    r177LBracket (r175E12) (r177LBracket (r175E12) (r177Full a b c d e f)) = r177Mixed 𝟘 b c d e := by
  have h := Cliff.eqB_of_check (lookup [a,b,c,d,e,f]) r177Lorentz_mixed_cert
  exact h

theorem r177Full_diag_cert : Cliff.checkB
    (Cliff.addB (r177Full (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5)) (Cliff.negB (r177Mixed PE.zero (vv i1) (vv i2) (vv i3) (vv i4))))
    (r175PEDiag (vv i0) (vv i5))=true := by decide +kernel

theorem r177Full_diag (a b c d e f : R175Scalar) :
    Cliff.addB (r177Full a b c d e f) (Cliff.negB (r177Mixed 𝟘 b c d e)) = r175Diag a f := by
  have h := Cliff.eqB_of_check (lookup [a,b,c,d,e,f]) r177Full_diag_cert
  exact h

theorem r177Lorentz_MinusExtract_cert : Cliff.checkB
    (Cliff.addB (Cliff.smulB ((vv i0) + -(vv i1)) (Cliff.addB (r177Mixed PE.zero (vv i0) (vv i1) (vv i2) (vv i3)) (r177LPEBracket (r175PEE12) (r177Mixed PE.zero (vv i0) (vv i1) (vv i2) (vv i3))))) (Cliff.negB (Cliff.smulB ((vv i2) + -(vv i3)) (r177LPEBracket (r175PEE34) (Cliff.addB (r177Mixed PE.zero (vv i0) (vv i1) (vv i2) (vv i3)) (r177LPEBracket (r175PEE12) (r177Mixed PE.zero (vv i0) (vv i1) (vv i2) (vv i3))))))))
    (Cliff.smulB (((vv i0) + -(vv i1))*((vv i0) + -(vv i1))+((vv i2) + -(vv i3))*((vv i2) + -(vv i3))) (Cliff.addB (r175PEE13) (Cliff.negB (r175PEE23))))=true := by decide +kernel

theorem r177Lorentz_MinusExtract (b c d e : R175Scalar) :
    Cliff.addB (Cliff.smulB (b + -c) (Cliff.addB (r177Mixed 𝟘 b c d e) (r177LBracket (r175E12) (r177Mixed 𝟘 b c d e)))) (Cliff.negB (Cliff.smulB (d + -e) (r177LBracket (r175E34) (Cliff.addB (r177Mixed 𝟘 b c d e) (r177LBracket (r175E12) (r177Mixed 𝟘 b c d e)))))) = Cliff.smulB ((b + -c)*(b + -c)+(d + -e)*(d + -e)) (Cliff.addB (r175E13) (Cliff.negB (r175E23))) := by
  have h := Cliff.eqB_of_check (lookup [b,c,d,e]) r177Lorentz_MinusExtract_cert
  exact h

theorem r177Lorentz_PlusExtract_cert : Cliff.checkB
    (Cliff.addB (Cliff.smulB ((vv i0)+(vv i1)) (Cliff.addB (r177Mixed PE.zero (vv i0) (vv i1) (vv i2) (vv i3)) (Cliff.negB (r177LPEBracket (r175PEE12) (r177Mixed PE.zero (vv i0) (vv i1) (vv i2) (vv i3)))))) (Cliff.negB (Cliff.smulB ((vv i2)+(vv i3)) (r177LPEBracket (r175PEE34) (Cliff.addB (r177Mixed PE.zero (vv i0) (vv i1) (vv i2) (vv i3)) (Cliff.negB (r177LPEBracket (r175PEE12) (r177Mixed PE.zero (vv i0) (vv i1) (vv i2) (vv i3)))))))))
    (Cliff.smulB (((vv i0)+(vv i1))*((vv i0)+(vv i1))+((vv i2)+(vv i3))*((vv i2)+(vv i3))) (Cliff.addB (r175PEE13) (r175PEE23)))=true := by decide +kernel

theorem r177Lorentz_PlusExtract (b c d e : R175Scalar) :
    Cliff.addB (Cliff.smulB (b+c) (Cliff.addB (r177Mixed 𝟘 b c d e) (Cliff.negB (r177LBracket (r175E12) (r177Mixed 𝟘 b c d e))))) (Cliff.negB (Cliff.smulB (d+e) (r177LBracket (r175E34) (Cliff.addB (r177Mixed 𝟘 b c d e) (Cliff.negB (r177LBracket (r175E12) (r177Mixed 𝟘 b c d e))))))) = Cliff.smulB ((b+c)*(b+c)+(d+e)*(d+e)) (Cliff.addB (r175E13) (r175E23)) := by
  have h := Cliff.eqB_of_check (lookup [b,c,d,e]) r177Lorentz_PlusExtract_cert
  exact h

theorem r177Lorentz_mixedProduct_cert : polyCheck
    ((((vv i0)+(vv i1))*((vv i0)+(vv i1))+((vv i2)+(vv i3))*((vv i2)+(vv i3)))*(((vv i0) + -(vv i1))*((vv i0) + -(vv i1))+((vv i2) + -(vv i3))*((vv i2) + -(vv i3))))
    ((((vv i0)*(vv i0)+(vv i2)*(vv i2))+ -((vv i1)*(vv i1)+(vv i3)*(vv i3)))*(((vv i0)*(vv i0)+(vv i2)*(vv i2))+ -((vv i1)*(vv i1)+(vv i3)*(vv i3)))+((((vv i0)*(vv i3) + -((vv i1)*(vv i2)))*((vv i0)*(vv i3) + -((vv i1)*(vv i2)))+((vv i0)*(vv i3) + -((vv i1)*(vv i2)))*((vv i0)*(vv i3) + -((vv i1)*(vv i2))))+(((vv i0)*(vv i3) + -((vv i1)*(vv i2)))*((vv i0)*(vv i3) + -((vv i1)*(vv i2)))+((vv i0)*(vv i3) + -((vv i1)*(vv i2)))*((vv i0)*(vv i3) + -((vv i1)*(vv i2))))))=true := by decide +kernel

theorem r177Lorentz_mixedProduct (b c d e : R175Scalar) :
    ((b+c)*(b+c)+(d+e)*(d+e))*((b + -c)*(b + -c)+(d + -e)*(d + -e)) = ((b*b+d*d)+ -(c*c+e*e))*((b*b+d*d)+ -(c*c+e*e))+(((b*e + -(c*d))*(b*e + -(c*d))+(b*e + -(c*d))*(b*e + -(c*d)))+((b*e + -(c*d))*(b*e + -(c*d))+(b*e + -(c*d))*(b*e + -(c*d)))) := by
  exact polyCheck_sound (lookup [b,c,d,e]) r177Lorentz_mixedProduct_cert

theorem r177Lorentz_sumAxes_cert : Cliff.checkB
    (Cliff.addB (Cliff.addB (r175PEE13) (r175PEE23)) (Cliff.addB (r175PEE13) (Cliff.negB (r175PEE23))))
    (Cliff.smulB (PE.one+PE.one) (r175PEE13))=true := by decide +kernel

theorem r177Lorentz_sumAxes  :
    Cliff.addB (Cliff.addB (r175E13) (r175E23)) (Cliff.addB (r175E13) (Cliff.negB (r175E23))) = Cliff.smulB (𝟙+𝟙) (r175E13) := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Lorentz_sumAxes_cert
  exact h

theorem r177Lorentz_E23_cert : Cliff.checkB
    (r177LPEBracket (r175PEE12) (r175PEE13))
    (Cliff.negB (r175PEE23))=true := by decide +kernel

theorem r177Lorentz_E23  :
    r177LBracket (r175E12) (r175E13) = Cliff.negB (r175E23) := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Lorentz_E23_cert
  exact h

theorem r177Lorentz_E14_cert : Cliff.checkB
    (r177LPEBracket (r175PEE34) (r175PEE13))
    (r175PEE14)=true := by decide +kernel

theorem r177Lorentz_E14  :
    r177LBracket (r175E34) (r175E13) = r175E14 := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Lorentz_E14_cert
  exact h

theorem r177Lorentz_E24_cert : Cliff.checkB
    (r177LPEBracket (r175PEE34) (r175PEE23))
    (r175PEE24)=true := by decide +kernel

theorem r177Lorentz_E24  :
    r177LBracket (r175E34) (r175E23) = r175E24 := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Lorentz_E24_cert
  exact h

theorem r177Lorentz_mixedInverses (b c d e : R175Scalar)
    (hd : 𝟘 < (b*e + -(c*d))*(b*e + -(c*d))) :
    ∃ i j : R175Scalar,
      i*((b+c)*(b+c)+(d+e)*(d+e))=𝟙 ∧
      j*((b + -c)*(b + -c)+(d + -e)*(d + -e))=𝟙 := by
  let Dp := (b+c)*(b+c)+(d+e)*(d+e)
  let Dm := (b + -c)*(b + -c)+(d + -e)*(d + -e)
  let q := (b*e + -(c*d))*(b*e + -(c*d))
  have hp : 𝟘 < Dp*Dm := by
    unfold Dp Dm
    rw [r177Lorentz_mixedProduct]
    have hq := r177Positive_add q q hd hd
    have hqq := r177Positive_add (q+q) (q+q) hq hq
    rw [add_comm]
    exact r177Positive_add_nonneg _ _ hqq (omegaReal_square_nonneg _)
  obtain ⟨k,hk⟩ := r177Positive_leftInverse (Dp*Dm) hp
  refine ⟨k*Dm,k*Dp,?_,?_⟩
  · rw [mul_assoc,mul_comm Dm Dp]
    exact hk
  · rw [mul_assoc]
    exact hk

theorem r177Lorentz_sixGenerators (S : r175Biv → Prop) (hS : r177Closed r177LorentzSigns S)
    (a b c d e f : R175Scalar) (hf : 𝟘 < f) (hd : 𝟘 < (b*e + -(c*d))*(b*e + -(c*d)))
    (hL : S r175E12) (hM : S (r177Full a b c d e f)) (B : r175Biv) : S B := by
  have ho := hS.bracket _ _ hL (hS.bracket _ _ hL hM)
  change S (r177LBracket r175E12 (r177LBracket r175E12 (r177Full a b c d e f))) at ho
  rw [r177Lorentz_mixed] at ho
  have hh := hS.plus _ _ hM (hS.minus _ ho)
  rw [r177Full_diag] at hh
  have hr := hS.plus _ _ hh (hS.minus _ (hS.scale a _ hL))
  rw [r175E34Extract] at hr
  obtain ⟨fi,hfi⟩ := r177Positive_leftInverse f hf
  have hR := r177Closed_cancelScale _ S hS fi f r175E34 hfi hr
  have hLO := hS.bracket _ _ hL ho
  change S (r177LBracket r175E12 (r177Mixed 𝟘 b c d e)) at hLO
  have hOM := hS.plus _ _ ho hLO
  have hOP := hS.plus _ _ ho (hS.minus _ hLO)
  have hROM := hS.bracket _ _ hR hOM
  change S (r177LBracket r175E34 _) at hROM
  have hROP := hS.bracket _ _ hR hOP
  change S (r177LBracket r175E34 _) at hROP
  have hminus := hS.plus _ _ (hS.scale (b + -c) _ hOM) (hS.minus _ (hS.scale (d + -e) _ hROM))
  rw [r177Lorentz_MinusExtract] at hminus
  have hplus := hS.plus _ _ (hS.scale (b+c) _ hOP) (hS.minus _ (hS.scale (d+e) _ hROP))
  rw [r177Lorentz_PlusExtract] at hplus
  obtain ⟨i,j,hi,hj⟩ := r177Lorentz_mixedInverses b c d e hd
  have hP := r177Closed_cancelScale _ S hS i _ _ hi hplus
  have hN := r177Closed_cancelScale _ S hS j _ _ hj hminus
  have hsum := hS.plus _ _ hP hN
  rw [r177Lorentz_sumAxes] at hsum
  have ht : TreeR.ofQ (eps (K := QStar) TreeN.one)*((𝟙 : R175Scalar)+𝟙)=𝟙 := by
    rw [left_distrib]
    simp only [mul_one,r165Half_add]
  have h13 := r177Closed_cancelScale _ S hS _ _ r175E13 ht hsum
  have h23' := hS.bracket _ _ hL h13
  change S (r177LBracket r175E12 r175E13) at h23'
  rw [r177Lorentz_E23] at h23'
  have h23 := r177Closed_negNeg _ S hS r175E23 h23'
  have h14 := hS.bracket _ _ hR h13
  change S (r177LBracket r175E34 r175E13) at h14
  rw [r177Lorentz_E14] at h14
  have h24 := hS.bracket _ _ hR h23
  change S (r177LBracket r175E34 r175E23) at h24
  rw [r177Lorentz_E24] at h24
  exact r177Six_span _ S hS hL h13 h23 h14 h24 hR B

theorem r177Lorentz_rotatedDet_cert : polyCheck
    (((vv i1)*(vv i3))*(-((vv i0)*(vv i3))) + -((-((vv i1)*(vv i2)))*(-((vv i0)*(vv i2)))))
    ((-((vv i0)*(vv i1)))*((vv i2)*(vv i2)+(vv i3)*(vv i3)))=true := by decide +kernel

theorem r177Lorentz_rotatedDet (b c u v : R175Scalar) :
    (c*v)*(-(b*v)) + -((-(c*u))*(-(b*u))) = (-(b*c))*(u*u+v*v) := by
  exact polyCheck_sound (lookup [b,c,u,v]) r177Lorentz_rotatedDet_cert

theorem r177Lorentz_rotatedDet_positive (b c u v : R175Scalar)
    (hb : 𝟘 < b) (hc : 𝟘 < c) (h : u*u+v*v=𝟙) :
    𝟘 < ((c*v)*(-(b*v)) + -((-(c*u))*(-(b*u))))*
      ((c*v)*(-(b*v)) + -((-(c*u))*(-(b*u)))) := by
  rw [r177Lorentz_rotatedDet,h,mul_one,neg_mul_neg]
  exact TreeR.mul_pos (TreeR.mul_pos hb hc) (TreeR.mul_pos hb hc)

theorem r177Lorentz_signFirst_cert : Cliff.checkB
    (r177SignBiv r177LorentzPESigns r175PEE12)
    (Cliff.negB (r175PEE12))=true := by decide +kernel

theorem r177Lorentz_signFirst  :
    r177SignBiv r177LorentzSigns r175E12 = Cliff.negB (r175E12) := by
  have h := Cliff.eqB_of_check (lookup [(𝟘 : R175Scalar)]) r177Lorentz_signFirst_cert
  exact h

theorem r177Lorentz_signSecond_cert : Cliff.checkB
    (r177SignBiv r177LorentzPESigns (r175Wedge ⟨(vv i4)*(vv i0),-((vv i5)*(vv i0)),(vv i2),PE.zero⟩ ⟨(vv i5)*(vv i1),(vv i4)*(vv i1),PE.zero,(vv i3)⟩))
    (r177Full (-(((vv i0)*(vv i1))*((vv i4)*(vv i4)+(vv i5)*(vv i5)))) (((vv i2)*(vv i1))*(vv i5)) (-(((vv i2)*(vv i1))*(vv i4))) (-(((vv i0)*(vv i3))*(vv i4))) (-(((vv i0)*(vv i3))*(vv i5))) ((vv i2)*(vv i3)))=true := by decide +kernel

theorem r177Lorentz_signSecond (r t s w u v : R175Scalar) :
    r177SignBiv r177LorentzSigns (r175Wedge ⟨u*r,-(v*r),s,𝟘⟩ ⟨v*t,u*t,𝟘,w⟩) = r177Full (-((r*t)*(u*u+v*v))) ((s*t)*v) (-((s*t)*u)) (-((r*w)*u)) (-((r*w)*v)) (s*w) := by
  have h := Cliff.eqB_of_check (lookup [r,t,s,w,u,v]) r177Lorentz_signSecond_cert
  exact h

theorem r177Lorentz_twistedPair_generates (r t s w u v : R175Scalar)
    (hr : 𝟘 < r) (ht : 𝟘 < t) (hs : 𝟘 < s) (hw : 𝟘 < w) (h : u*u+v*v=𝟙)
    (B : r175Biv) : r177Generated r177LorentzSigns
      (r177SignBiv r177LorentzSigns r175E12)
      (r177SignBiv r177LorentzSigns (r175Wedge ⟨u*r,-(v*r),s,𝟘⟩ ⟨v*t,u*t,𝟘,w⟩)) B := by
  intro S hS hL hM
  rw [r177Lorentz_signFirst] at hL
  rw [r177Lorentz_signSecond,h,mul_one] at hM
  exact r177Lorentz_sixGenerators S hS _ _ _ _ _ _ (TreeR.mul_pos hs hw)
    (r177Lorentz_rotatedDet_positive (r*w) (s*t) u v (TreeR.mul_pos hr hw) (TreeR.mul_pos hs ht) h)
    (r177Closed_negNeg _ S hS r175E12 hL) hM B

end Rootless
end LocalStar
