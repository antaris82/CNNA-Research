import Rootless_Global.G603MarkedShellSpinAction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r166ShellQuarter (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (X : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p X (r165ShellComplex p v c cs ds X)

def r166ShellQuarterInverse (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (X : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) (omegaHaarCompletion_add p X (r166ShellSpinInverse p v c cs ds X))

theorem r166ShellQuarter_action (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellQuarter p v c cs ds (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds (x + -y) (y+x) := by
  unfold r166ShellQuarter
  rw [r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r166ShellPlane_add p v c cs ds]

theorem r166ShellQuarterInverse_action (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellQuarterInverse p v c cs ds (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds ((TreeR.ofQ (eps (K := QStar) TreeN.one))*(x+y)) ((TreeR.ofQ (eps (K := QStar) TreeN.one))*(y + -x)) := by
  unfold r166ShellQuarterInverse
  rw [r166ShellSpinInverse_action p v c cs ds hc hd he h2 h3,r166ShellPlane_add p v c cs ds,r166ShellPlane_scale p v c cs ds]

theorem r166Half_double (x : TreeR QStar) :
    (TreeR.ofQ (eps (K := QStar) TreeN.one))*(x+x) = x := by
  rw [← omegaRealTwo_mul_eq_add,← mul_assoc,r165Half_two,one_mul]

theorem r166Quarter_sum (x y : TreeR QStar) :
    (x + -y) + (y+x) = x+x := by
  rw [← add_assoc,LocalStar.sub_add_cancel']

theorem r166Quarter_diff (x y : TreeR QStar) :
    (y+x) + -(x + -y) = y+y := by
  rw [LocalStar.neg_sub_eq,add_add_add_comm,add_neg_cancel,add_zero]

theorem r166ShellQuarter_inverse_left (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellQuarterInverse p v c cs ds (r166ShellQuarter p v c cs ds (r165ShellPlane p v c cs ds x y)) = r165ShellPlane p v c cs ds x y := by
  rw [r166ShellQuarter_action p v c cs ds hc hd he h2 h3,r166ShellQuarterInverse_action p v c cs ds hc hd he h2 h3,r166Quarter_sum,r166Quarter_diff,r166Half_double,r166Half_double]

theorem r166ShellQuarter_inverse_right (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellQuarter p v c cs ds (r166ShellQuarterInverse p v c cs ds (r165ShellPlane p v c cs ds x y)) = r165ShellPlane p v c cs ds x y := by
  rw [r166ShellQuarterInverse_action p v c cs ds hc hd he h2 h3,r166ShellQuarter_action p v c cs ds hc hd he h2 h3]
  have hleft : (TreeR.ofQ (eps (K := QStar) TreeN.one))*(x+y) + -((TreeR.ofQ (eps (K := QStar) TreeN.one))*(y + -x)) = x := by
    rw [← mul_neg,← left_distrib,LocalStar.neg_sub_eq,add_add_add_comm,add_neg_cancel,add_zero,r166Half_double]
  have hright : (TreeR.ofQ (eps (K := QStar) TreeN.one))*(y + -x) + (TreeR.ofQ (eps (K := QStar) TreeN.one))*(x+y) = y := by
    rw [← left_distrib,r166Quarter_sum,r166Half_double]
  rw [hleft,hright]

theorem r166ShellQuarter_square (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellQuarter p v c cs ds (r166ShellQuarter p v c cs ds (r165ShellPlane p v c cs ds x y)) = omegaHaarCompletion_scale p omegaRealTwo (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y)) := by
  rw [r166ShellQuarter_action p v c cs ds hc hd he h2 h3,r166ShellQuarter_action p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r166ShellPlane_scale p v c cs ds,omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add]
  have hleft : (x + -y) + -(y+x) = -y + -y := by
    rw [neg_add,add_comm (-y) (-x),add_add_add_comm,add_neg_cancel,zero_add]
  have hright : (y+x)+(x + -y) = x+x := by
    rw [add_comm y x,add_add_add_comm,add_neg_cancel,add_zero]
  rw [hleft,hright]

theorem r166ShellQuarter_conjugate_S (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellQuarter p v c cs ds (r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r166ShellQuarterInverse p v c cs ds (r165ShellPlane p v c cs ds x y))) = r165ShellMixed p v c cs ds (r165ShellPlane p v c cs ds x y) := by
  rw [r166ShellQuarterInverse_action p v c cs ds hc hd he h2 h3,r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r166ShellQuarter_action p v c cs ds hc hd he h2 h3,r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,neg_neg]
  have hleft : (TreeR.ofQ (eps (K := QStar) TreeN.one))*(x+y) + (TreeR.ofQ (eps (K := QStar) TreeN.one))*(y + -x) = y := by
    rw [← left_distrib,add_comm (x+y) (y + -x),r166Quarter_sum,r166Half_double]
  have hright : -((TreeR.ofQ (eps (K := QStar) TreeN.one))*(y + -x)) + (TreeR.ofQ (eps (K := QStar) TreeN.one))*(x+y) = x := by
    rw [← mul_neg,← left_distrib,LocalStar.neg_sub_eq,add_comm x y,r166Quarter_sum,r166Half_double]
  rw [hleft,hright]

theorem r166ShellQuarter_conjugate_F (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellQuarter p v c cs ds (r165ShellMixed p v c cs ds (r166ShellQuarterInverse p v c cs ds (r165ShellPlane p v c cs ds x y))) = omegaHaarCompletion_neg p (r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r165ShellPlane p v c cs ds x y)) := by
  rw [r166ShellQuarterInverse_action p v c cs ds hc hd he h2 h3,r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,r166ShellQuarter_action p v c cs ds hc hd he h2 h3,r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r166ShellPlane_neg p v c cs ds,neg_neg]
  have hleft : (TreeR.ofQ (eps (K := QStar) TreeN.one))*(y + -x) + -((TreeR.ofQ (eps (K := QStar) TreeN.one))*(x+y)) = -x := by
    rw [← mul_neg,← left_distrib,neg_add,add_comm (-x) (-y),add_add_add_comm,add_neg_cancel,zero_add,r166Half_double]
  have hright : (TreeR.ofQ (eps (K := QStar) TreeN.one))*(x+y) + (TreeR.ofQ (eps (K := QStar) TreeN.one))*(y + -x) = y := by
    rw [← left_distrib,add_comm (x+y) (y + -x),r166Quarter_sum,r166Half_double]
  rw [hleft,hright]

end Rootless
end LocalStar
