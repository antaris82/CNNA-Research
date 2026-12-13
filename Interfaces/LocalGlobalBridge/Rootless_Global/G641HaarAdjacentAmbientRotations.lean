import Rootless_Global.G640HaarAmbientNoncommutativity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r174NormalizeWeight_exists (cs : List TreeN)
    (hc : TreeN.PathLT TreeN.zero (countL cs)) :
    ∃ r : TreeR QStar, 𝟘 < r ∧ (r*r)*(𝟙 + -r164MarkedShellReciprocal cs)=𝟙 := by
  rw [r168MarkedWeight_real]
  obtain ⟨r,hp,he⟩ := r172PositiveQ_normalizer 𝟙 (r168WeightQ (countL cs))
    (zero_lt_one (K := QStar)) (r168WeightQ_pos _ hc)
  rw [TreeR.ofQ_one] at he
  exact ⟨r,hp,he⟩

theorem r174NormalizeResidual_exists (cs ds : List TreeN)
    (hd : TreeN.PathLT TreeN.zero (countL ds)) :
    ∃ r : TreeR QStar, 𝟘 < r ∧ (r*r)*((𝟙 + -r164MarkedShellReciprocal ds)*
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal ds))))=𝟙 := by
  rw [r168MarkedResidual_real]
  obtain ⟨r,hp,he⟩ := r172PositiveQ_normalizer 𝟙 (r168ResidualWeightQ (countL cs) (countL ds))
    (zero_lt_one (K := QStar)) (r168ResidualWeightQ_pos _ _ hd)
  rw [TreeR.ofQ_one] at he
  exact ⟨r,hp,he⟩

theorem r174MiddleReciprocal_pos_lt_weight (ds : List TreeN)
    (h3 : countL ds=TreeN.succ (TreeN.succ TreeN.one)) :
    𝟘 < r164MarkedShellReciprocal ds ∧ r164MarkedShellReciprocal ds < (𝟙 + -r164MarkedShellReciprocal ds) := by
  rw [r167TernaryWeight_real ds h3,r167Quarter_real ds h3]
  constructor
  · exact TreeR.ofQ_lt_ofQ (inv_pos (natCast_pos (K := QStar) (TreeN.zero_lt_succ _)))
  · exact TreeR.ofQ_lt_ofQ (show r167QuarterQ < r167TernaryWeightQ by decide +kernel)

theorem r174PositiveCorrelation_nonunit (r h m : TreeR QStar) (hr : 𝟘 < r)
    (hh : 𝟘 < h) (hlt : h < m) (hn : (r*r)*m=𝟙) :
    (r*r)*h≠𝟘 ∧ (𝟙 : TreeR QStar) + -(((r*r)*h)*((r*r)*h))≠𝟘 := by
  have hp := TreeR.mul_pos (TreeR.mul_pos hr hr) hh
  have hq := TreeR.mul_lt_mul_of_pos_left (TreeR.mul_pos hr hr) hlt
  rw [hn] at hq
  refine ⟨r171Positive_ne_zero _ hp,?_⟩
  intro he
  have hs : ((r*r)*h)*((r*r)*h)=𝟙*𝟙 := by
    rw [mul_one]
    exact (CRing.eq_of_add_neg_eq_zero he).symm
  have heq := r171PositiveSquare_unique _ _ hp (TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))) hs
  rw [heq] at hq
  exact TreeR.lt_irrefl _ hq

theorem r174MarkedAdjacent_ambient_noncommute (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm' : TreeN.PathLT TreeN.zero (countL ds))
    (hl : TreeN.PathLT TreeN.zero (countL es)) (h3 : countL ds=TreeN.succ (TreeN.succ TreeN.one)) :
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
      ∀ q k : r173RotationCoord, r173RotationUnit q → q≠r173RotationOne → k≠r173RotationOne →
        ∃ U : R174Vector p,
          r174AmbientRotation p B' X' q (r174AmbientRotation p C' Y' k U) ≠
          r174AmbientRotation p C' Y' k (r174AmbientRotation p B' X' q U) := by
  dsimp only
  obtain ⟨r,hr,hrn⟩ := r174NormalizeWeight_exists ds hm'
  obtain ⟨s,hs,hsn⟩ := r174NormalizeResidual_exists ds cs hb
  obtain ⟨t,ht,htn⟩ := r174NormalizeResidual_exists ds es hl
  rw [mul_comm ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hsn
  obtain ⟨hB,hXB,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨hC,hYC,hY⟩ := r168Marked_diagonal_target p (omegaStep TreeN.zero v c) d ds es hd he hm
  obtain ⟨hBC,hBY,hXC,_⟩ := r168Marked_diagonal_cross p v c d cs ds es hc hd he hv hm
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
  refine ⟨r,s,t,hr,hs,ht,hE,hF,?_⟩
  intro q k hq hnq hnk
  have h1 : omegaHaarCompletion_pair p B' C'=(r*r)*r164MarkedShellReciprocal ds := by
    unfold B' C'
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hBC,← mul_assoc]
  have h2 : omegaHaarCompletion_pair p X' C'=𝟘 := by
    unfold X' C'
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hXC,mul_zero,mul_zero]
  have h4 : omegaHaarCompletion_pair p B' Y'=𝟘 := by
    unfold B' Y'
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hBY,mul_zero,mul_zero]
  obtain ⟨hp,hlt⟩ := r174MiddleReciprocal_pos_lt_weight ds h3
  obtain ⟨hnez,hneone⟩ := r174PositiveCorrelation_nonunit r _ _ hr hp hlt hrn
  exact ⟨_,r174AmbientRotation_cross_noncommute p B' X' C' Y' hE hF _ h1 h2 h4 hnez hneone q k hq hnq hnk⟩

end Rootless
end LocalStar
