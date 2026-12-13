import Rootless_Global.G612HaarConformalCriterion
import Rootless_Global.G604MarkedShellRationalRotor

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r168MarkedHalfPlane_complex (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (ha : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal ds) = TreeR.ofQ (eps (K := QStar) TreeN.one))
    (x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds (-y) x :=
  r165HalfPlane_complex p _ _ (r164MarkedShellProjector_selfAdjoint p v cs)
    (r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero v c) ds) _
    (r164MarkedShellProjector_idem p v cs hc _) (r167MarkedHalfMode_product p v c cs ds hc hd hv ha)
    (r164MarkedShellProjector_idem p (omegaStep TreeN.zero v c) ds hd _) x y

theorem r168BinaryTernaryBinary_intertwines (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2' : countL es = TreeN.succ TreeN.one) (x y : TreeR QStar) :
    r167BinaryTernaryBinary_transport p v c d ds es (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y)) =
      r165ShellComplex p (omegaStep TreeN.zero v c) d ds es
        (r167BinaryTernaryBinary_transport p v c d ds es (r165ShellPlane p v c cs ds x y)) := by
  have hb : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es) = TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor es ds h2' h3
  rw [r165ShellPlane_complex p v c cs ds hc hd hv h2 h3,
    r167BinaryTernaryBinary_transport_coordinates p v c d cs ds es hc hd he hv hm h2 h3 h2' (-y) x,
    r167BinaryTernaryBinary_transport_coordinates p v c d cs ds es hc hd he hv hm h2 h3 h2' x y,
    r168MarkedHalfPlane_complex p (omegaStep TreeN.zero v c) d ds es hd he hm hb]
  rw [← mul_neg,neg_add,add_comm (-y) (-x),add_comm (-y) x]

theorem r168Frame_pair (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p)
    (w : TreeR QStar) (hA : omegaHaarCompletion_pair p A A = w) (hB : omegaHaarCompletion_pair p B B = w)
    (ho : omegaHaarCompletion_pair p A B = 𝟘) (x y s t : TreeR QStar) :
    omegaHaarCompletion_pair p
      (omegaHaarCompletion_add p (omegaHaarCompletion_scale p x A) (omegaHaarCompletion_scale p y B))
      (omegaHaarCompletion_add p (omegaHaarCompletion_scale p s A) (omegaHaarCompletion_scale p t B)) =
      w*(x*s+y*t) := by
  have ho' := (omegaHaarCompletion_pair_comm p B A).trans ho
  rw [left_distrib w]
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hA,hB,ho,ho',mul_zero,add_zero,zero_add,
    mul_comm,mul_left_comm]

theorem r168MarkedHalfPlane_pair (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (ha : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs)*(𝟙 + -r164MarkedShellReciprocal ds) = TreeR.ofQ (eps (K := QStar) TreeN.one))
    (x y s t : TreeR QStar) :
    omegaHaarCompletion_pair p (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t) =
      (𝟙 + -r164MarkedShellReciprocal cs)*(x*s+y*t) := by
  unfold r165ShellPlane r165HalfPlane
  have hA := r167MarkedShell_mode_pair_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv)
  have hB := (r165HalfMode_complex_pair p (r164MarkedShellProjector p v cs)
    (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds)
    (r164MarkedShellProjector_selfAdjoint p v cs) (r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero v c) ds)
    (r165ShellMode p v c cs) (r164MarkedShellProjector_idem p v cs hc _) (r167MarkedHalfMode_product p v c cs ds hc hd hv ha)
    (r164MarkedShellProjector_idem p (omegaStep TreeN.zero v c) ds hd _)).trans hA
  exact r168Frame_pair p _ _ _ hA hB (r165HalfMode_orthogonal p _ _ (r164MarkedShellProjector_selfAdjoint p v cs)
    (r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero v c) ds) _) x y s t

open PolyId

theorem r168QuarterDot_cert :
    polyCheck ((PE.var TreeN.zero + -(PE.var TreeN.one))*(PE.var (TreeN.succ TreeN.one) + -(PE.var (TreeN.succ (TreeN.succ TreeN.one)))) +
      (PE.var TreeN.zero + PE.var TreeN.one)*(PE.var (TreeN.succ TreeN.one) + PE.var (TreeN.succ (TreeN.succ TreeN.one))))
      ((PE.var TreeN.zero*PE.var (TreeN.succ TreeN.one) + PE.var TreeN.one*PE.var (TreeN.succ (TreeN.succ TreeN.one))) +
       (PE.var TreeN.zero*PE.var (TreeN.succ TreeN.one) + PE.var TreeN.one*PE.var (TreeN.succ (TreeN.succ TreeN.one)))) = true := by decide +kernel

theorem r168QuarterDot (x y s t : TreeR QStar) :
    (x + -y)*(s + -t)+(x+y)*(s+t) = omegaRealTwo*(x*s+y*t) := by
  rw [omegaRealTwo_mul_eq_add]
  exact polyCheck_sound (lookup [x,y,s,t]) r168QuarterDot_cert

theorem r168ScaledQuarter_pair (a m x y s t : TreeR QStar)
    (ha : a*m = TreeR.ofQ (eps (K := QStar) TreeN.one)) :
    m*((a*(x + -y))*(a*(s + -t))+(a*(x+y))*(a*(s+t))) = a*(x*s+y*t) := by
  calc
    _ = (m*(a*a))*((x + -y)*(s + -t)+(x+y)*(s+t)) := by
      rw [left_distrib m,left_distrib (m*(a*a))]
      simp only [mul_assoc,mul_comm,mul_left_comm]
    _ = (a*(omegaRealTwo*(a*m)))*(x*s+y*t) := by
      rw [r168QuarterDot]
      simp only [mul_assoc,mul_comm,mul_left_comm]
    _ = _ := by rw [ha,r165Two_half,mul_one]

theorem r168BinaryTernaryBinary_pair_preserved (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2' : countL es = TreeN.succ TreeN.one) (x y s t : TreeR QStar) :
    omegaHaarCompletion_pair p
      (r167BinaryTernaryBinary_transport p v c d ds es (r165ShellPlane p v c cs ds x y))
      (r167BinaryTernaryBinary_transport p v c d ds es (r165ShellPlane p v c cs ds s t)) =
      omegaHaarCompletion_pair p (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t) := by
  have ha := r164BinaryTernaryShell_angleFactor cs ds h2 h3
  have hb : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es) = TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor es ds h2' h3
  have hprod : TreeR.ofQ r167BinaryWeightQ * TreeR.ofQ r167TernaryWeightQ = TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [← r167BinaryWeight_real cs h2,← r167TernaryWeight_real ds h3]
    exact ha
  rw [r167BinaryTernaryBinary_transport_coordinates p v c d cs ds es hc hd he hv hm h2 h3 h2' x y,
    r167BinaryTernaryBinary_transport_coordinates p v c d cs ds es hc hd he hv hm h2 h3 h2' s t,
    r168MarkedHalfPlane_pair p (omegaStep TreeN.zero v c) d ds es hd he hm hb,
    r168MarkedHalfPlane_pair p v c cs ds hc hd hv ha,r167BinaryWeight_real cs h2,r167TernaryWeight_real ds h3]
  exact r168ScaledQuarter_pair _ _ x y s t hprod

theorem r168BinaryTernaryBinary_inverse_coordinates (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2' : countL es = TreeN.succ TreeN.one) (x y : TreeR QStar) :
    r167BinaryTernaryBinary_transport p v c d ds es
      (r165ShellPlane p v c cs ds (TreeR.ofQ r167TernaryWeightQ*(x+y)) (TreeR.ofQ r167TernaryWeightQ*(y + -x))) =
      r165ShellPlane p (omegaStep TreeN.zero v c) d ds es x y := by
  have hprod : TreeR.ofQ r167BinaryWeightQ * TreeR.ofQ r167TernaryWeightQ = TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [← r167BinaryWeight_real cs h2,← r167TernaryWeight_real ds h3]
    exact r164BinaryTernaryShell_angleFactor cs ds h2 h3
  rw [r167BinaryTernaryBinary_transport_coordinates p v c d cs ds es hc hd he hv hm h2 h3 h2']
  have hx : TreeR.ofQ r167BinaryWeightQ*(TreeR.ofQ r167TernaryWeightQ*(x+y) + -(TreeR.ofQ r167TernaryWeightQ*(y + -x))) = x := by
    rw [← mul_neg,← left_distrib,← mul_assoc,hprod,LocalStar.neg_sub_eq,add_add_add_comm,add_neg_cancel,add_zero,r166Half_double]
  have hy : TreeR.ofQ r167BinaryWeightQ*(TreeR.ofQ r167TernaryWeightQ*(x+y) + TreeR.ofQ r167TernaryWeightQ*(y + -x)) = y := by
    rw [← left_distrib,← mul_assoc,hprod,add_comm (x+y) (y + -x),r166Quarter_sum,r166Half_double]
  rw [hx,hy]

end Rootless
end LocalStar
