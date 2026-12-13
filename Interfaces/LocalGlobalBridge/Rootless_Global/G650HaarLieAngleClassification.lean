import Rootless_Global.G649HaarMarkedQuaternionChart

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r175FirstCross_count (ds : List TreeN) (h : TreeN.PathLT TreeN.zero (countL ds)) :
    r175FirstCrossQ ds=inv (natCast (countL ds)) := by
  unfold r175FirstCrossQ
  rw [← inv_mul_distrib (LocalStar.ne_zero_of_pos (r168WeightQ_pos _ h)) (natCast_succ_ne_zero _),r168WeightQ_mul_count]

theorem r175FirstGap_positive (ds : List TreeN) (h : TreeN.PathLT TreeN.zero (countL ds))
    (hmid : TreeN.PathLT TreeN.one (countL ds)) : 𝟘 < r175FirstGapQ ds := by
  have hn := natCast_lt (K := QStar) hmid
  rw [natCast_one] at hn
  have hh := inv_lt_inv (zero_lt_one (K := QStar)) hn
  rw [inv_one] at hh
  let r : QStar := inv (natCast (countL ds))
  have hp : 𝟘 < r := inv_pos (natCast_pos h)
  have hlt : r < 𝟙 := hh
  have hs := mul_le_mul_of_nonneg_left (le_of_lt hp) (le_of_lt hlt)
  rw [mul_one] at hs
  have hl : r*r < 𝟙 := lt_of_le_of_lt hs hlt
  have he := TOField.add_lt_add_left (𝟙 : QStar) (TOField.neg_lt_neg hl)
  rw [add_neg_cancel] at he
  unfold r175FirstGapQ
  rw [r175FirstCross_count ds h]
  exact he

theorem r175Gap_factor_cert : polyCheck
    (((vv i0*(PE.one + -(vv i0*vv i1)))*(vv i2*(PE.one + -(vv i1*vv i2)))) +
      -((vv i0*((PE.one + -vv i1)*vv i2))*(vv i0*((PE.one + -vv i1)*vv i2))))
    ((vv i0*vv i2)*((PE.one + -vv i0)*(PE.one + -vv i2)+
      (PE.one + -vv i1)*(vv i0*(PE.one + -vv i2)+vv i2*(PE.one + -vv i0))))=true := by decide +kernel

theorem r175Gap_factor (a m z : QStar) :
    (a*(𝟙 + -(a*m)))*(z*(𝟙 + -(m*z))) + -((a*((𝟙 + -m)*z))*(a*((𝟙 + -m)*z))) =
      (a*z)*((𝟙 + -a)*(𝟙 + -z)+(𝟙 + -m)*(a*(𝟙 + -z)+z*(𝟙 + -a))) :=
  polyCheck_sound (lookup [a,m,z]) r175Gap_factor_cert

theorem r175QComplement_positive (a : QStar) (ha : a < 𝟙) : 𝟘 < 𝟙 + -a := by
  have he := TOField.add_lt_add_left (𝟙 : QStar) (TOField.neg_lt_neg ha)
  rw [add_neg_cancel] at he
  exact he

theorem r175QPositive_add (a b : QStar) (ha : 𝟘 < a) (hb : 𝟘 < b) : 𝟘 < a+b :=
  lt_trans ha (lt_add_of_pos_right hb)

theorem r175SecondGap_positive (cs ds es : List TreeN)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hd : TreeN.PathLT TreeN.zero (countL es)) :
    𝟘 < r175SecondGapQ cs ds es := by
  let a := r168WeightQ (countL cs)
  let m := r168WeightQ (countL ds)
  let z := r168WeightQ (countL es)
  let u := r168ResidualWeightQ (countL ds) (countL cs)
  let v := r168ResidualWeightQ (countL ds) (countL es)
  let k := a*((𝟙 + -m)*z)
  have ha : 𝟘 < a := r168WeightQ_pos _ hb
  have hz : 𝟘 < z := r168WeightQ_pos _ hd
  have ha' : 𝟘 < 𝟙 + -a := r175QComplement_positive a (r168WeightQ_lt_one _)
  have hz' : 𝟘 < 𝟙 + -z := r175QComplement_positive z (r168WeightQ_lt_one _)
  have hm' : 𝟘 < 𝟙 + -m := r175QComplement_positive m (r168WeightQ_lt_one _)
  have hu : 𝟘 < u := r168ResidualWeightQ_pos _ _ hb
  have hv : 𝟘 < v := r168ResidualWeightQ_pos _ _ hd
  have hgap : 𝟘 < u*v + -(k*k) := by
    change 𝟘 < (a*(𝟙 + -(m*a)))*(z*(𝟙 + -(m*z))) + -(k*k)
    rw [mul_comm m a]
    unfold k
    rw [r175Gap_factor]
    exact mul_pos (mul_pos ha hz) (r175QPositive_add _ _ (mul_pos ha' hz')
      (mul_pos hm' (r175QPositive_add _ _ (mul_pos ha hz') (mul_pos hz ha'))))
  have hc : (𝟙 : QStar)+ -m=inv (natCast (TreeN.succ (countL ds))) := by
    unfold m r168WeightQ
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  have hi : (inv u*inv v)*(u*v)=𝟙 := by
    calc
      _ = (inv u*u)*(inv v*v) := by simp only [mul_comm,mul_left_comm,mul_assoc]
      _ = 𝟙 := by rw [inv_mul_cancel' (LocalStar.ne_zero_of_pos hu),inv_mul_cancel' (LocalStar.ne_zero_of_pos hv),one_mul]
  have hp := mul_pos (mul_pos (inv_pos hu) (inv_pos hv)) hgap
  rw [left_distrib,hi,mul_neg] at hp
  unfold k at hp
  rw [hc] at hp
  exact hp

theorem r175MixedDet_cert : polyCheck
    (((vv i0*vv i3)*(vv i0*vv i3))+ -((-(vv i2*vv i1))*(-(vv i2*vv i1))))
    ((vv i0*vv i0)*(vv i3*vv i3)+ -((vv i2*vv i2)*(vv i1*vv i1)))=true := by decide +kernel

theorem r175MixedDet_complement_cert : polyCheck
    ((vv i0*vv i0)*(PE.one + -(vv i1*vv i1)) + -((PE.one + -(vv i0*vv i0))*(vv i1*vv i1)))
    (vv i0*vv i0 + -(vv i1*vv i1))=true := by decide +kernel

theorem r175MixedDet (r t s w : R175Scalar) (hs : s*s=𝟙 + -(r*r)) (hw : w*w=𝟙 + -(t*t)) :
    (r*w)*(r*w) + -((-(s*t))*(-(s*t)))=r*r + -(t*t) := by
  calc
    _ = (r*r)*(w*w)+ -((s*s)*(t*t)) := polyCheck_sound (lookup [r,t,s,w]) r175MixedDet_cert
    _ = r*r + -(t*t) := by
      rw [hs,hw]
      exact polyCheck_sound (lookup [r,t]) r175MixedDet_complement_cert

theorem r175Second_conformal (r t s w : R175Scalar) (hr : 𝟘 < r) (ht : 𝟘 < t) (hs : 𝟘 < s) (hw : 𝟘 < w)
    (hss : s*s=𝟙 + -(r*r)) (hww : w*w=𝟙 + -(t*t)) (he : r*r=t*t)
    (S : r175Biv → Prop) (hS : r175Closed S)
    (hX : S r175E12) (hY : S (r175Second (r*t) (r*w) (-(s*t)) (s*w))) :
    S r175E12 ∧ S r175E34 ∧ S (r175Off 𝟙 (-𝟙)) ∧ S (Cliff.addB r175E13 r175E24) := by
  have hh := r175MixedDet r t s w hss hww
  rw [he,add_neg_cancel,neg_mul_neg] at hh
  have hp := r171PositiveSquare_unique _ _ (TreeR.mul_pos hr hw) (TreeR.mul_pos hs ht) (CRing.eq_of_add_neg_eq_zero hh)
  obtain ⟨di,hdi⟩ := TreeR.exists_inv_of_apart (x:=s*w) (Or.inr (TreeR.mul_pos hs hw))
  obtain ⟨bi,hbi⟩ := TreeR.exists_inv_of_apart (x:=r*w) (Or.inr (TreeR.mul_pos hr hw))
  rw [← hp] at hY
  exact r175Conformal_fourGenerators S hS (r*t) (r*w) (s*w) di bi
    ((mul_comm _ _).trans hdi) ((mul_comm _ _).trans hbi) hX hY

theorem r175Second_nonconformal (r t s w : R175Scalar) (hs : 𝟘 < s) (hw : 𝟘 < w)
    (hss : s*s=𝟙 + -(r*r)) (hww : w*w=𝟙 + -(t*t))
    (ha : TreeR.RApart (r*r + -(t*t)) 𝟘) (S : r175Biv → Prop) (hS : r175Closed S)
    (hX : S r175E12) (hY : S (r175Second (r*t) (r*w) (-(s*t)) (s*w))) :
    S r175E12 ∧ S r175E13 ∧ S r175E23 ∧ S r175E14 ∧ S r175E24 ∧ S r175E34 := by
  obtain ⟨di,hdi⟩ := TreeR.exists_inv_of_apart (x:=s*w) (Or.inr (TreeR.mul_pos hs hw))
  obtain ⟨ei,hei⟩ := TreeR.exists_inv_of_apart ha
  rw [← r175MixedDet r t s w hss hww] at hei
  exact r175Nonconformal_sixGenerators S hS (r*t) (r*w) (-(s*t)) (s*w) di ei
    ((mul_comm _ _).trans hdi) ((mul_comm _ _).trans hei) hX hY

theorem r175CrossCriterion (a m z h r t u v : R175Scalar)
    (ha : a≠𝟘) (hz : z≠𝟘) (hh : h≠𝟘) (hm : m≠𝟘) (hu : u≠𝟘) (hv : v≠𝟘)
    (hu' : u=a*(𝟙 + -(a*m))) (hv' : v=z*(𝟙 + -(m*z)))
    (hr : (r*r)*(m*m)=h*h) (ht : (t*t)*(u*v)=(a*(h*z))*(a*(h*z))) :
    r*r=t*t ↔ a*m+m*z=𝟙 := by
  have hmul : (r*r)*((m*m)*(u*v))=(h*h)*(u*v) := by
    rw [← mul_assoc,hr]
  have hmul' : (t*t)*((m*m)*(u*v))=((a*(h*z))*(a*(h*z)))*(m*m) := by
    rw [mul_comm (m*m) (u*v),← mul_assoc,ht]
  have he : r*r=t*t ↔ (h*h)*(u*v)=((a*(h*z))*(a*(h*z)))*(m*m) := by
    constructor
    · intro h
      rw [← hmul,← hmul',h]
    · intro h
      have hh' := hmul.trans (h.trans hmul'.symm)
      rw [mul_comm (r*r),mul_comm (t*t)] at hh'
      exact TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hm hm) (TreeR.mul_ne_zero' hu hv)) hh'
  rw [he,hu',hv']
  exact r168Conformal_crossProduct_iff a m z h ha hz hh

theorem r175Marked_fourFrame_nonunary (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es))
    (hmore : TreeN.PathLT TreeN.one (countL ds)) :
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
        (∀ U, r175SimpleAction p (omegaHaarCompletion_scale p r B) (omegaHaarCompletion_scale p s X) U =
          r175BivAction p F r175E12 U) ∧
        (∀ U, r175SimpleAction p (omegaHaarCompletion_scale p r C) (omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t Y)) U =
          r175BivAction p F (r175Second (j*k) (j*n) (-(l*k)) (l*n)) U) :=
  r175Marked_fourFrame_exists p v c d cs ds es hc hd he hv hm hb hmid hlast
    (r175FirstGap_positive ds hmid hmore) (r175SecondGap_positive cs ds es hb hlast)

end Rootless
end LocalStar
