import Rootless_Global.G651HaarGeneratedBivectorClassification

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r176FirstCross_cleared (ds : List TreeN)
    (hm : TreeN.PathLT TreeN.zero (countL ds)) :
    let m := r168WeightQ (countL ds)
    let h := inv (natCast (K := QStar) (TreeN.succ (countL ds)))
    (r175FirstCrossQ ds*r175FirstCrossQ ds)*(m*m)=h*h := by
  dsimp only
  unfold r175FirstCrossQ
  have hi := inv_mul_cancel' (LocalStar.ne_zero_of_pos (r168WeightQ_pos _ hm))
  calc
    _ = ((inv (r168WeightQ (countL ds))*r168WeightQ (countL ds))*
      (inv (r168WeightQ (countL ds))*r168WeightQ (countL ds)))*
      (inv (natCast (TreeN.succ (countL ds)))*inv (natCast (TreeN.succ (countL ds)))) := by
        simp only [mul_comm,mul_left_comm,mul_assoc]
    _ = _ := by rw [hi,one_mul,one_mul]

theorem r176SecondCross_cleared (cs ds es : List TreeN)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hd : TreeN.PathLT TreeN.zero (countL es)) :
    let a := r168WeightQ (countL cs)
    let z := r168WeightQ (countL es)
    let h := inv (natCast (K := QStar) (TreeN.succ (countL ds)))
    let u := r168ResidualWeightQ (countL ds) (countL cs)
    let v := r168ResidualWeightQ (countL ds) (countL es)
    r175SecondSquareQ cs ds es*(u*v)=(a*(h*z))*(a*(h*z)) := by
  dsimp only
  unfold r175SecondSquareQ
  let u := r168ResidualWeightQ (countL ds) (countL cs)
  let v := r168ResidualWeightQ (countL ds) (countL es)
  let k := r168WeightQ (countL cs)*(inv (natCast (TreeN.succ (countL ds)))*r168WeightQ (countL es))
  change (inv u*inv v)*(k*k)*(u*v)=k*k
  calc
    _ = ((inv u*u)*(inv v*v))*(k*k) := by simp only [mul_comm,mul_left_comm,mul_assoc]
    _ = _ := by rw [inv_mul_cancel' (LocalStar.ne_zero_of_pos (r168ResidualWeightQ_pos _ _ hb)),
      inv_mul_cancel' (LocalStar.ne_zero_of_pos (r168ResidualWeightQ_pos _ _ hd)),one_mul,one_mul]

theorem r176Marked_cross_criterion (cs ds es : List TreeN) (j k : R175Scalar)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hd : TreeN.PathLT TreeN.zero (countL es))
    (hj : j=TreeR.ofQ (r175FirstCrossQ ds)) (hk : k*k=TreeR.ofQ (r175SecondSquareQ cs ds es)) :
    let a := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal cs
    let m := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal ds
    let z := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal es
    j*j=k*k ↔ a*m+m*z=𝟙 := by
  dsimp only
  let a := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal cs
  let m := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal ds
  let z := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal es
  let h := r164MarkedShellReciprocal ds
  let u := a*(𝟙 + -(a*m))
  let v := z*(𝟙 + -(m*z))
  have ha : a≠𝟘 := r171MarkedWeight_ne_zero cs hb
  have hm' : m≠𝟘 := r171MarkedWeight_ne_zero ds hm
  have hz : z≠𝟘 := r171MarkedWeight_ne_zero es hd
  have hh : h≠𝟘 := r168OfQ_ne_zero (inv_ne_zero (natCast_succ_ne_zero _))
  have hu : u≠𝟘 := r171MarkedResidual_ne_zero ds cs hb
  have hv : v≠𝟘 := by
    unfold v m z
    rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es)]
    exact r171MarkedResidual_ne_zero ds es hd
  have hj' : (j*j)*(m*m)=h*h := by
    unfold m h
    rw [hj,r168MarkedWeight_real ds]
    unfold r164MarkedShellReciprocal
    simp only [← TreeR.ofQ_mul]
    exact congrArg TreeR.ofQ (r176FirstCross_cleared ds hm)
  have hk' : (k*k)*(u*v)=(a*(h*z))*(a*(h*z)) := by
    unfold u v a m z h
    rw [mul_comm (𝟙 + -r164MarkedShellReciprocal cs) (𝟙 + -r164MarkedShellReciprocal ds),
      r168MarkedResidual_real ds cs,r168MarkedResidual_real ds es,hk,
      r168MarkedWeight_real cs,r168MarkedWeight_real es]
    unfold r164MarkedShellReciprocal
    simp only [← TreeR.ofQ_mul]
    exact congrArg TreeR.ofQ (r176SecondCross_cleared cs ds es hb hd)
  exact r175CrossCriterion a m z h j k u v ha hz hh hm' hu hv rfl rfl hj' hk'

theorem r176Marked_generated_classification (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es))
    (hmore : TreeN.PathLT TreeN.one (countL ds)) :
    let w := omegaStep TreeN.zero v c
    let a := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal cs
    let m := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal ds
    let z := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal es
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let X := r168Residual p (r165ShellMode p v c cs) B a
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) C z
    ∃ F : R175Frame p, ∃ r s t j k l n : R175Scalar,
      (∀ U, r175SimpleAction p (omegaHaarCompletion_scale p r B) (omegaHaarCompletion_scale p s X) U =
        r175BivAction p F r175E12 U) ∧
      (∀ U, r175SimpleAction p (omegaHaarCompletion_scale p r C) (omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t Y)) U =
        r175BivAction p F (r175Second (j*k) (j*n) (-(l*k)) (l*n)) U) ∧
      (a*m+m*z=𝟙 → ∀ L, r176Generated r175E12 (r175Second (j*k) (j*n) (-(l*k)) (l*n)) L ↔ r175U2Member L) ∧
      (a*m+m*z≠𝟙 → ∀ L, r176Generated r175E12 (r175Second (j*k) (j*n) (-(l*k)) (l*n)) L) := by
  dsimp only
  obtain ⟨r,s,t,_,_,_,F,j,k,l,n,hj,hk,hl,hn,hjp,hkp,hlp,hnp,hA,hB⟩ :=
    r175Marked_fourFrame_nonunary p v c d cs ds es hc hd he hv hm hb hmid hlast hmore
  have hcrit := r176Marked_cross_criterion cs ds es j k hb hmid hlast hj hk
  dsimp only at hcrit
  have hj2 : j*j=TreeR.ofQ (r175FirstCrossQ ds*r175FirstCrossQ ds) := by
    rw [hj,TreeR.ofQ_mul]
  obtain ⟨hyes,hno⟩ := r176QCross_classification j k l n _ _ hjp hkp hlp hnp hl hn hj2 hk
  refine ⟨F,r,s,t,j,k,l,n,hA,hB,?_,?_⟩
  · intro heq
    apply hyes
    apply TreeR.ofQ_injective
    rw [← hj2,← hk]
    exact hcrit.mpr heq
  · intro hne
    apply hno
    intro heq
    apply hne
    apply hcrit.mp
    rw [hj2,hk,heq]

end Rootless
end LocalStar
