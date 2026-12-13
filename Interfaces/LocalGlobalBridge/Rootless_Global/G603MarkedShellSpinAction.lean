import Rootless_Global.G599MarkedShellCliffordPlane
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r166ShellPlane_add (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (x y a b : TreeR QStar) :
    omegaHaarCompletion_add p (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds a b) = r165ShellPlane p v c cs ds (x+a) (y+b) := by
  unfold r165ShellPlane r165HalfPlane
  apply omegaHaarCompletion_pair_ext p
  intro C
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,right_distrib]
  exact add_add_add_comm _ _ _ _

theorem r166ShellPlane_scale (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (t x y : TreeR QStar) :
    omegaHaarCompletion_scale p t (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds (t*x) (t*y) := by
  unfold r165ShellPlane r165HalfPlane
  apply omegaHaarCompletion_pair_ext p
  intro C
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,left_distrib,mul_assoc]

theorem r166ShellPlane_neg (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (x y : TreeR QStar) :
    omegaHaarCompletion_neg p (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds (-x) (-y) := by
  exact r165HalfPlane_neg p (r164MarkedShellProjector p v cs) (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) (r165ShellMode p v c cs) x y

def r166ShellSpinInverse (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (X : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_neg p (r165ShellComplex p v c cs ds X)

theorem r166ShellSpinInverse_action (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellSpinInverse p v c cs ds (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds y (-x) := by
  unfold r166ShellSpinInverse
  rw [r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r166ShellPlane_neg p v c cs ds,neg_neg]

theorem r166ShellSpin_inverse_left (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r166ShellSpinInverse p v c cs ds (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y)) = r165ShellPlane p v c cs ds x y := by
  rw [r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r166ShellSpinInverse_action p v c cs ds hc hd he h2 h3,neg_neg]

theorem r166ShellSpin_inverse_right (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r166ShellSpinInverse p v c cs ds (r165ShellPlane p v c cs ds x y)) = r165ShellPlane p v c cs ds x y := by
  rw [r166ShellSpinInverse_action p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,neg_neg]

theorem r166ShellSpin_conjugate_S (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r166ShellSpinInverse p v c cs ds (r165ShellPlane p v c cs ds x y))) = omegaHaarCompletion_neg p (r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r165ShellPlane p v c cs ds x y)) := by
  rw [r166ShellSpinInverse_action p v c cs ds hc hd he h2 h3,r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r166ShellPlane_neg p v c cs ds]
  simp only [neg_neg]

theorem r166ShellSpin_conjugate_F (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r165ShellMixed p v c cs ds (r166ShellSpinInverse p v c cs ds (r165ShellPlane p v c cs ds x y))) = omegaHaarCompletion_neg p (r165ShellMixed p v c cs ds (r165ShellPlane p v c cs ds x y)) := by
  rw [r166ShellSpinInverse_action p v c cs ds hc hd he h2 h3,r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,r166ShellPlane_neg p v c cs ds]

def r166ShellVector (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (a b : TreeR QStar) (X : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p (omegaHaarCompletion_scale p a (r165ProjectorReflection p (r164MarkedShellProjector p v cs) X))
    (omegaHaarCompletion_scale p b (r165ShellMixed p v c cs ds X))

theorem r166ShellVector_action (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (a b x y : TreeR QStar) :
    r166ShellVector p v c cs ds a b (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds (a*x+b*y) (a*(-y)+b*x) := by
  unfold r166ShellVector
  rw [r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,r166ShellPlane_scale p v c cs ds,r166ShellPlane_scale p v c cs ds,r166ShellPlane_add p v c cs ds]

theorem r166ShellVector_conjugate (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (a b x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r166ShellVector p v c cs ds a b (r166ShellSpinInverse p v c cs ds (r165ShellPlane p v c cs ds x y))) = r166ShellVector p v c cs ds (-a) (-b) (r165ShellPlane p v c cs ds x y) := by
  rw [r166ShellSpinInverse_action p v c cs ds hc hd he h2 h3,r166ShellVector_action p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r166ShellVector_action p v c cs ds hc hd he h2 h3]
  have hleft : -(a * -(-x) + b*y) = (-a)*x + (-b)*y := by
    rw [neg_neg,neg_add,neg_mul,neg_mul]
  have hright : a*y+b*(-x) = (-a)*(-y)+(-b)*x := by
    rw [neg_mul_neg,mul_neg,neg_mul]
  rw [hleft,hright]

theorem r166ShellVector_faithful (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (a b a1 b1 : TreeR QStar)
    (hh : ∀ x y : TreeR QStar, r166ShellVector p v c cs ds a b (r165ShellPlane p v c cs ds x y) = r166ShellVector p v c cs ds a1 b1 (r165ShellPlane p v c cs ds x y)) :
    a = a1 ∧ b = b1 := by
  have hh0 := hh (𝟙 : TreeR QStar) 𝟘
  simp only [r166ShellVector_action p v c cs ds hc hd he h2 h3,neg_zero,mul_one,mul_zero,add_zero,zero_add] at hh0
  exact r165ShellPlane_coordinates_injective p v c cs ds hc hd he h2 h3 a b a1 b1 hh0

theorem r166Real_eq_neg_zero (x : TreeR QStar) (hx : x = -x) :
    x = 𝟘 := by
  have hd : x+x = 𝟘 := by
    calc
      x+x = -x+x := congrArg (fun t => t+x) hx
      _ = 𝟘 := neg_add_cancel x
  have hh := congrArg (fun t : TreeR QStar => (TreeR.ofQ (eps (K := QStar) TreeN.one))*t) hd
  change TreeR.ofQ (eps (K := QStar) TreeN.one) * (x+x) = TreeR.ofQ (eps (K := QStar) TreeN.one) * 𝟘 at hh
  rw [← omegaRealTwo_mul_eq_add,← mul_assoc,r165Half_two,one_mul,mul_zero] at hh
  exact hh

theorem r166ShellSpin_square_not_fixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) (hn : ¬ (x = 𝟘 ∧ y = 𝟘)) :
    r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y)) ≠ r165ShellPlane p v c cs ds x y := by
  intro hh
  rw [r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3] at hh
  have hh0 := r165ShellPlane_coordinates_injective p v c cs ds hc hd he h2 h3 (-x) (-y) x y hh
  exact hn ⟨r166Real_eq_neg_zero x hh0.1.symm,r166Real_eq_neg_zero y hh0.2.symm⟩

theorem r166ShellSpin_not_fixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) (hn : ¬ (x = 𝟘 ∧ y = 𝟘)) :
    r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y) ≠ r165ShellPlane p v c cs ds x y := by
  intro hh
  apply r166ShellSpin_square_not_fixed p v c cs ds hc hd he h2 h3 x y hn
  calc
    _ = r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y) := congrArg (r165ShellComplex p v c cs ds) hh
    _ = _ := hh

theorem r166ShellSpin_cube_not_fixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) (hn : ¬ (x = 𝟘 ∧ y = 𝟘)) :
    r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y))) ≠ r165ShellPlane p v c cs ds x y := by
  intro hh
  have hh0 := congrArg (r165ShellComplex p v c cs ds) hh
  change r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y)))) = r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y) at hh0
  rw [r165ShellPlane_complex_four p v c cs ds hc hd he h2 h3] at hh0
  exact r166ShellSpin_not_fixed p v c cs ds hc hd he h2 h3 x y hn hh0.symm

theorem r166ShellVector_double_conjugation (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (a b x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r166ShellVector p v c cs ds a b (r166ShellSpinInverse p v c cs ds (r166ShellSpinInverse p v c cs ds (r165ShellPlane p v c cs ds x y))))) = r166ShellVector p v c cs ds a b (r165ShellPlane p v c cs ds x y) := by
  rw [r166ShellSpinInverse_action p v c cs ds hc hd he h2 h3,r166ShellSpinInverse_action p v c cs ds hc hd he h2 h3,r166ShellVector_action p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r166ShellVector_action p v c cs ds hc hd he h2 h3]
  simp only [neg_neg,mul_neg,neg_add]

theorem r166ShellVector_conjugation_not_identity (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (a b : TreeR QStar) (hn : ¬ (a = 𝟘 ∧ b = 𝟘)) :
    ¬ (∀ x y : TreeR QStar, r165ShellComplex p v c cs ds (r166ShellVector p v c cs ds a b (r166ShellSpinInverse p v c cs ds (r165ShellPlane p v c cs ds x y))) = r166ShellVector p v c cs ds a b (r165ShellPlane p v c cs ds x y)) := by
  intro hh
  have hv : ∀ x y : TreeR QStar, r166ShellVector p v c cs ds (-a) (-b) (r165ShellPlane p v c cs ds x y) = r166ShellVector p v c cs ds a b (r165ShellPlane p v c cs ds x y) := by
    intro x y
    exact (r166ShellVector_conjugate p v c cs ds hc hd he h2 h3 a b x y).symm.trans (hh x y)
  have hc0 := r166ShellVector_faithful p v c cs ds hc hd he h2 h3 (-a) (-b) a b hv
  exact hn ⟨r166Real_eq_neg_zero a hc0.1.symm,r166Real_eq_neg_zero b hc0.2.symm⟩

theorem r166ShellSpin_bivector (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellMixed p v c cs ds (r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r165ShellPlane p v c cs ds x y)) =
      r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y) := by
  unfold r165ShellMixed
  rw [r165ShellPlane_reflection_square p v c cs ds hc hd he h2 h3]

open PolyId

theorem r166VectorSquareX_cert :
    polyCheck (PE.var TreeN.zero * (PE.var TreeN.zero * PE.var (TreeN.succ TreeN.one) + PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ TreeN.one))) +
      PE.var TreeN.one * (PE.var TreeN.zero * (-(PE.var (TreeN.succ (TreeN.succ TreeN.one)))) + PE.var TreeN.one * PE.var (TreeN.succ TreeN.one)))
      ((PE.var TreeN.zero * PE.var TreeN.zero + PE.var TreeN.one * PE.var TreeN.one) * PE.var (TreeN.succ TreeN.one)) = true := by decide +kernel

theorem r166VectorSquareY_cert :
    polyCheck (PE.var TreeN.zero * (-(PE.var TreeN.zero * (-(PE.var (TreeN.succ (TreeN.succ TreeN.one)))) + PE.var TreeN.one * PE.var (TreeN.succ TreeN.one))) +
      PE.var TreeN.one * (PE.var TreeN.zero * PE.var (TreeN.succ TreeN.one) + PE.var TreeN.one * PE.var (TreeN.succ (TreeN.succ TreeN.one))))
      ((PE.var TreeN.zero * PE.var TreeN.zero + PE.var TreeN.one * PE.var TreeN.one) * PE.var (TreeN.succ (TreeN.succ TreeN.one))) = true := by decide +kernel

theorem r166ShellVector_square (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (a b x y : TreeR QStar) :
    r166ShellVector p v c cs ds a b (r166ShellVector p v c cs ds a b (r165ShellPlane p v c cs ds x y)) =
      omegaHaarCompletion_scale p (a*a+b*b) (r165ShellPlane p v c cs ds x y) := by
  rw [r166ShellVector_action p v c cs ds hc hd he h2 h3,r166ShellVector_action p v c cs ds hc hd he h2 h3,r166ShellPlane_scale p v c cs ds]
  have hx : a*(a*x+b*y)+b*(a*(-y)+b*x) = (a*a+b*b)*x :=
    polyCheck_sound (lookup [a,b,x,y]) r166VectorSquareX_cert
  have hy : a*(-(a*(-y)+b*x))+b*(a*x+b*y) = (a*a+b*b)*y :=
    polyCheck_sound (lookup [a,b,x,y]) r166VectorSquareY_cert
  rw [hx,hy]

end Rootless
end LocalStar
