import Phase3_0006.ComplexLie

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

open PolyId

private theorem p3g_alg_outer_second_cert : polyCheck (((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ TreeN.zero))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ TreeN.zero))))*(PE.var TreeN.zero) + -(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var TreeN.zero) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) + -(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var TreeN.zero) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -(((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var TreeN.zero) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ TreeN.zero)))))) (((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero) + -((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var TreeN.zero) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))*(PE.var (TreeN.succ TreeN.zero))))))) = true := by decide +kernel
private theorem p3g_alg_outer_second (a n c x y : TreeR QStar) : (x*c + -(y*n))*((x*c + -(y*n))*a + -((x*a + -(y*c))*c)) + -((x*a + -(y*c))*((x*c + -(y*n))*c + -((x*a + -(y*c))*n))) = (n*a + -(c*c))*(x*(x*a + -(y*c)) + -(y*(x*c + -(y*n)))) :=
  polyCheck_sound (ρ := lookup [a,n,c,x,y]) p3g_alg_outer_second_cert

private theorem p3g_alg_outer_skew_cert : polyCheck ((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)) + -((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) (-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))) + -((PE.var (TreeN.succ TreeN.zero))*(PE.var TreeN.zero)))) = true := by decide +kernel
private theorem p3g_alg_outer_skew (a b c d : TreeR QStar) : a*b + -(c*d) = -(d*c + -(b*a)) :=
  polyCheck_sound (ρ := lookup [a,b,c,d]) p3g_alg_outer_skew_cert

theorem p3g_outer_skew_adjoint (p : OmegaNode TreeN.zero) (A U X Y : R174Vector p) :
    omegaHaarCompletion_pair p X (r187OuterSkew p A U Y) =
      -omegaHaarCompletion_pair p (r187OuterSkew p A U X) Y := by
  rw [p3b_outer_skew_pair,omegaHaarCompletion_pair_comm p (r187OuterSkew p A U X) Y,
    p3b_outer_skew_pair,omegaHaarCompletion_pair_comm p X A,omegaHaarCompletion_pair_comm p X U,
    omegaHaarCompletion_pair_comm p Y A,omegaHaarCompletion_pair_comm p Y U]
  exact p3g_alg_outer_skew _ _ _ _

theorem p3g_outer_energy_coordinates (p : OmegaNode TreeN.zero) (A U X : R174Vector p) :
    let a := omegaHaarCompletion_pair p A A
    let n := omegaHaarCompletion_pair p U U
    let c := omegaHaarCompletion_pair p A U
    let x := omegaHaarCompletion_pair p U X
    let y := omegaHaarCompletion_pair p A X
    omegaHaarCompletion_pair p (r187OuterSkew p A U X) (r187OuterSkew p A U X) =
      x*(x*a + -(y*c)) + -(y*(x*c + -(y*n))) := by
  dsimp only
  rw [p3b_outer_skew_pair p A U (r187OuterSkew p A U X) X,
    omegaHaarCompletion_pair_comm p (r187OuterSkew p A U X) A,
    omegaHaarCompletion_pair_comm p (r187OuterSkew p A U X) U,
    p3b_outer_skew_pair p A U A X,p3b_outer_skew_pair p A U U X,
    omegaHaarCompletion_pair_comm p U A]

def p3gOuterGram (p : OmegaNode TreeN.zero) (A U : R174Vector p) : TreeR QStar :=
  omegaHaarCompletion_pair p U U * omegaHaarCompletion_pair p A A +
    -(omegaHaarCompletion_pair p A U * omegaHaarCompletion_pair p A U)

theorem p3g_outer_gram_nonneg (p : OmegaNode TreeN.zero) (A U : R174Vector p) :
    (𝟘 : TreeR QStar) ≤ p3gOuterGram p A U := by
  have h := r61C_haarPair_cauchySchwarz p A U
  rw [mul_comm (omegaHaarCompletion_pair p A A) (omegaHaarCompletion_pair p U U)] at h
  have hh := TreeR.add_le_add_right (-(omegaHaarCompletion_pair p A U * omegaHaarCompletion_pair p A U)) h
  rw [add_neg_cancel] at hh
  exact hh

theorem p3g_outer_second_energy (p : OmegaNode TreeN.zero) (A U X : R174Vector p) :
    omegaHaarCompletion_pair p (r187OuterSkew p A U (r187OuterSkew p A U X))
      (r187OuterSkew p A U (r187OuterSkew p A U X)) =
      p3gOuterGram p A U * omegaHaarCompletion_pair p (r187OuterSkew p A U X) (r187OuterSkew p A U X) := by
  rw [p3g_outer_energy_coordinates p A U (r187OuterSkew p A U X),
    p3g_outer_energy_coordinates p A U X,
    p3b_outer_skew_pair p A U U X,p3b_outer_skew_pair p A U A X,
    omegaHaarCompletion_pair_comm p U A]
  unfold p3gOuterGram
  exact p3g_alg_outer_second _ _ _ _ _

theorem p3g_outer_sharp_upper (p : OmegaNode TreeN.zero) (A U X : R174Vector p) :
    omegaHaarCompletion_pair p (r187OuterSkew p A U X) (r187OuterSkew p A U X) ≤
      p3gOuterGram p A U * omegaHaarCompletion_pair p X X := by
  let S := r187OuterSkew p A U
  let q := omegaHaarCompletion_pair p (S X) (S X)
  let r := omegaHaarCompletion_pair p X X
  let g := p3gOuterGram p A U
  have hg := p3g_outer_gram_nonneg p A U
  have hr := omegaHaarCompletion_pair_nonneg p X
  have hgr : (𝟘 : TreeR QStar) ≤ g*r := by
    have h := TreeR.mul_le_mul_of_nonneg_left hg hr
    rw [mul_zero] at h
    exact h
  have hc := r61C_haarPair_cauchySchwarz p X (S (S X))
  change omegaHaarCompletion_pair p X (r187OuterSkew p A U (S X)) *
    omegaHaarCompletion_pair p X (r187OuterSkew p A U (S X)) ≤
    r * omegaHaarCompletion_pair p (r187OuterSkew p A U (S X)) (r187OuterSkew p A U (S X)) at hc
  rw [p3g_outer_skew_adjoint p A U X (S X),neg_mul_neg,p3g_outer_second_energy p A U X] at hc
  change q*q ≤ r*(g*q) at hc
  rw [← mul_assoc, mul_comm r g, mul_comm (g*r) q] at hc
  change q ≤ g*r
  apply TreeR.le_of_not_lt
  intro h
  have hq : (𝟘 : TreeR QStar) < q := TreeR.lt_of_le_of_lt hgr h
  exact TreeR.not_lt_of_le hc (TreeR.mul_lt_mul_of_pos_left hq h)

theorem p3g_outer_tail_sharp_upper (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) (X : R174Vector o) :
    let A := omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π n)
    let U := r249Eta o b π
    let N := TreeR.ofQ (r249NormSq b (Word.depth π))
    let B := TreeR.ofQ (p3cTailQ b (Word.depth π) (b+n))
    omegaHaarCompletion_pair o (r187OuterSkew o A U X) (r187OuterSkew o A U X) ≤
      (N*B + -(B*B))*omegaHaarCompletion_pair o X X := by
  dsimp only
  have h := p3g_outer_sharp_upper o (omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π n)) (r249Eta o b π) X
  unfold p3gOuterGram at h
  rw [r249_eta_norm,p3f_tail_pair_ancestor,omegaHaarCompletion_pair_self o (omegaHaarCompletion_difference o (p3cArityLimit o b π) (p3dStage o b π n))] at h
  change _ ≤ (TreeR.ofQ (r249NormSq b (Word.depth π))*r73HaarSqDist o (p3cArityLimit o b π) (p3dStage o b π n) +
    -(TreeR.ofQ (p3cTailQ b (Word.depth π) (b+n))*TreeR.ofQ (p3cTailQ b (Word.depth π) (b+n)))) * omegaHaarCompletion_pair o X X at h
  rw [p3c_arity_limit_exact_tail] at h
  exact h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3g_outer_skew_adjoint
#print axioms LocalStar.Rootless.p3g_outer_energy_coordinates
#print axioms LocalStar.Rootless.p3gOuterGram
#print axioms LocalStar.Rootless.p3g_outer_gram_nonneg
#print axioms LocalStar.Rootless.p3g_outer_second_energy
#print axioms LocalStar.Rootless.p3g_outer_sharp_upper
#print axioms LocalStar.Rootless.p3g_outer_tail_sharp_upper
