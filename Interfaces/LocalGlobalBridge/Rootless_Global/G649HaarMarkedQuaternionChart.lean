import Rootless_Global.G648HaarAdjacentOrthogonalChart

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r175Marked_normalized_cross (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm' : TreeN.PathLT TreeN.zero (countL ds))
    (hl : TreeN.PathLT TreeN.zero (countL es)) :
    let w := omegaStep TreeN.zero v c
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let X := r168Residual p (r165ShellMode p v c cs) B a
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) C z
    ∃ r s t : TreeR QStar, 𝟘 < r ∧ 𝟘 < s ∧ 𝟘 < t ∧
      let B' := omegaHaarCompletion_scale p r B
      let X' := omegaHaarCompletion_scale p s X
      let C' := omegaHaarCompletion_scale p r C
      let Y' := omegaHaarCompletion_scale p t Y
      r170OrthonormalFrame p B' X' ∧ r170OrthonormalFrame p C' Y' ∧
      omegaHaarCompletion_pair p B' C'=(r*r)*r164MarkedShellReciprocal ds ∧
      omegaHaarCompletion_pair p X' Y'= -(s*t*(a*(r164MarkedShellReciprocal ds*z))) ∧
      omegaHaarCompletion_pair p X' C'=𝟘 ∧ omegaHaarCompletion_pair p B' Y'=𝟘 ∧
      (r*r)*(𝟙 + -r164MarkedShellReciprocal ds)=𝟙 ∧
      (s*s)*(a*(𝟙 + -(a*(𝟙 + -r164MarkedShellReciprocal ds))))=𝟙 ∧
      (t*t)*(z*(𝟙 + -((𝟙 + -r164MarkedShellReciprocal ds)*z)))=𝟙 := by
  dsimp only
  obtain ⟨r,hr,hrn⟩ := r174NormalizeWeight_exists ds hm'
  obtain ⟨s,hs,hsn⟩ := r174NormalizeResidual_exists ds cs hb
  obtain ⟨t,ht,htn⟩ := r174NormalizeResidual_exists ds es hl
  rw [mul_comm ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hsn
  obtain ⟨hB,hXB,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨hC,hYC,hY⟩ := r168Marked_diagonal_target p (omegaStep TreeN.zero v c) d ds es hd he hm
  obtain ⟨hBC,hBY,hXC,hXY⟩ := r168Marked_diagonal_cross p v c d cs ds es hc hd he hv hm
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  let C := r165ShellMode p (omegaStep TreeN.zero v c) d ds
  let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
  let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es
    (r163EdgeUnit p (omegaStep TreeN.zero v c,d))) C (𝟙 + -r164MarkedShellReciprocal es)
  let B' := omegaHaarCompletion_scale p r B
  let X' := omegaHaarCompletion_scale p s X
  let C' := omegaHaarCompletion_scale p r C
  let Y' := omegaHaarCompletion_scale p t Y
  have hE : r170OrthonormalFrame p B' X' := r170NormalizeFrame p B X _ _ r s hB hX hXB hrn hsn
  have hF : r170OrthonormalFrame p C' Y' := r170NormalizeFrame p C Y _ _ r t hC hY hYC hrn htn
  have h1 : omegaHaarCompletion_pair p B' C'=(r*r)*r164MarkedShellReciprocal ds := by
    unfold B' C'
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hBC,← mul_assoc]
  have h2 : omegaHaarCompletion_pair p X' C'=𝟘 := by
    unfold X' C'
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hXC,mul_zero,mul_zero]
  have h4 : omegaHaarCompletion_pair p B' Y'=𝟘 := by
    unfold B' Y'
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hBY,mul_zero,mul_zero]
  have h3 : omegaHaarCompletion_pair p X' Y'= -(s*t*( (𝟙 + -r164MarkedShellReciprocal cs)*
      (r164MarkedShellReciprocal ds*(𝟙 + -r164MarkedShellReciprocal es)))) := by
    unfold X' Y'
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hXY,mul_neg,mul_neg,← mul_assoc]
  exact ⟨r,s,t,hr,hs,ht,hE,hF,h1,h3,h2,h4,hrn,hsn,htn⟩


def r175FirstCrossQ (ds : List TreeN) : QStar :=
  inv (r168WeightQ (countL ds))*inv (natCast (TreeN.succ (countL ds)))

def r175FirstGapQ (ds : List TreeN) : QStar := 𝟙 + -(r175FirstCrossQ ds*r175FirstCrossQ ds)

def r175SecondSquareQ (cs ds es : List TreeN) : QStar :=
  let a := r168WeightQ (countL cs)
  let z := r168WeightQ (countL es)
  let h := inv (natCast (TreeN.succ (countL ds)))
  let k := a*(h*z)
  (inv (r168ResidualWeightQ (countL ds) (countL cs))*inv (r168ResidualWeightQ (countL ds) (countL es)))*(k*k)

def r175SecondGapQ (cs ds es : List TreeN) : QStar := 𝟙 + -r175SecondSquareQ cs ds es

theorem r175SquareNorm_inverse (x u v : R175Scalar) (hx : (x*x)*u=𝟙) (hv : v*u=𝟙) : x*x=v := by
  apply TreeR.inv_unique (x:=u)
  · exact (mul_comm _ _).trans hx
  · exact (mul_comm _ _).trans hv

theorem r175FirstCross_real (ds : List TreeN) (r : R175Scalar)
    (hm : TreeN.PathLT TreeN.zero (countL ds)) (hr : (r*r)*(𝟙 + -r164MarkedShellReciprocal ds)=𝟙) :
    (r*r)*r164MarkedShellReciprocal ds=TreeR.ofQ (r175FirstCrossQ ds) := by
  rw [r175SquareNorm_inverse r _ _ hr (r168MarkedWeightInverse_spec ds hm)]
  unfold r168MarkedWeightInverse r164MarkedShellReciprocal r175FirstCrossQ
  rw [← TreeR.ofQ_mul]

theorem r175SecondCross_square (cs ds es : List TreeN) (s t : R175Scalar)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hd : TreeN.PathLT TreeN.zero (countL es))
    (hs : (s*s)*((𝟙 + -r164MarkedShellReciprocal cs)*
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal ds))))=𝟙)
    (ht : (t*t)*((𝟙 + -r164MarkedShellReciprocal es)*
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es))))=𝟙) :
    let k := (𝟙 + -r164MarkedShellReciprocal cs)*(r164MarkedShellReciprocal ds*(𝟙 + -r164MarkedShellReciprocal es))
    (-(s*t*k))*(-(s*t*k))=TreeR.ofQ (r175SecondSquareQ cs ds es) := by
  dsimp only
  rw [mul_comm ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs) (𝟙 + -r164MarkedShellReciprocal ds)] at hs
  have hs' := r175SquareNorm_inverse s _ _ hs (r168MarkedResidualInverse_spec ds cs hb)
  have ht' := r175SquareNorm_inverse t _ _ ht (r168MarkedResidualInverse_spec ds es hd)
  let k : R175Scalar := (𝟙 + -r164MarkedShellReciprocal cs)*(r164MarkedShellReciprocal ds*(𝟙 + -r164MarkedShellReciprocal es))
  change (-(s*t*k))*(-(s*t*k))=_
  calc
    _ = ((s*s)*(t*t))*(k*k) := by rw [neg_mul_neg]; simp only [mul_comm,mul_left_comm,mul_assoc]
    _ = TreeR.ofQ (r175SecondSquareQ cs ds es) := by
      rw [hs',ht']
      unfold k r168MarkedResidualInverse r175SecondSquareQ
      rw [r168MarkedWeight_real cs,r168MarkedWeight_real es]
      unfold r164MarkedShellReciprocal
      simp only [← TreeR.ofQ_mul]

theorem r175Normalizer_complement_square (l g : R175Scalar) (h : (l*l)*g=𝟙) : (l*g)*(l*g)=g := by
  calc
    _ = ((l*l)*g)*g := by simp only [mul_comm,mul_left_comm]
    _ = g := by rw [h,one_mul]

theorem r175Marked_fourFrame_exists (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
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
        (∀ U, r175SimpleAction p (omegaHaarCompletion_scale p r B) (omegaHaarCompletion_scale p s X) U =
          r175BivAction p F r175E12 U) ∧
        (∀ U, r175SimpleAction p (omegaHaarCompletion_scale p r C) (omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t Y)) U =
          r175BivAction p F (r175Second (j*k) (j*n) (-(l*k)) (l*n)) U) := by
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
  obtain ⟨F,hA,hB⟩ := r175Adjacent_frame_actions p (omegaHaarCompletion_scale p r B) X C (omegaHaarCompletion_neg p Y) j k l n hE hF' h1 h2' h4' h3 hl hh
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
    TreeR.mul_pos hlp hgp,TreeR.mul_pos hnp hgq,hA,hB⟩
  · exact r175Normalizer_complement_square l _ hl
  · exact r175Normalizer_complement_square n _ hh

end Rootless
end LocalStar
