import Rootless_Global.G598HaarHalfAnglePlane

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r165ShellMode (p v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN) :=
  r164MarkedShellProjector p v cs (r163EdgeUnit p (v,c))

def r165ShellComplex (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) :=
  r165ProjectorComplex p (r164MarkedShellProjector p v cs)
    (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds)

def r165ShellPlane (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (x y : TreeR QStar) :=
  r165HalfPlane p (r164MarkedShellProjector p v cs)
    (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) (r165ShellMode p v c cs) x y

theorem r165ShellMode_product (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) :
    r164MarkedShellProjector p v cs (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r165ShellMode p v c cs)) =
      omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) (r165ShellMode p v c cs) := by
  have h := r164BinaryTernaryShell_angle p v c cs ds hc hd he h2 h3
  dsimp only at h
  rw [r164MarkedShellProjector_idem p v cs hc] at h
  exact h

theorem r165ShellPlane_complex (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds (-y) x :=
  r165HalfPlane_complex p _ _ (r164MarkedShellProjector_selfAdjoint p v cs)
    (r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero v c) ds) _
    (r164MarkedShellProjector_idem p v cs hc _) (r165ShellMode_product p v c cs ds hc hd he h2 h3)
    (r164MarkedShellProjector_idem p (omegaStep TreeN.zero v c) ds hd _) x y

theorem r165ShellPlane_reflection (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r165ShellPlane p v c cs ds x y) =
      r165ShellPlane p v c cs ds x (-y) :=
  r165HalfPlane_reflection p _ _ (r164MarkedShellProjector_selfAdjoint p v cs) _
    (r164MarkedShellProjector_idem p v cs hc _) (r165ShellMode_product p v c cs ds hc hd he h2 h3) x y

theorem r165ShellPlane_complex_square (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y)) =
      omegaHaarCompletion_neg p (r165ShellPlane p v c cs ds x y) := by
  rw [r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3]
  exact (r165HalfPlane_neg p _ _ _ x y).symm

def r165ShellMixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (U : OmegaHaarNamedEnergyCompletion p) :=
  r165ShellComplex p v c cs ds (r165ProjectorReflection p (r164MarkedShellProjector p v cs) U)

theorem r165ShellPlane_mixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellMixed p v c cs ds (r165ShellPlane p v c cs ds x y) = r165ShellPlane p v c cs ds y x := by
  unfold r165ShellMixed
  rw [r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,neg_neg]

theorem r165ShellPlane_mixed_square (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellMixed p v c cs ds (r165ShellMixed p v c cs ds (r165ShellPlane p v c cs ds x y)) = r165ShellPlane p v c cs ds x y := by
  rw [r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,r165ShellPlane_mixed p v c cs ds hc hd he h2 h3]

theorem r165ShellPlane_clifford (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellMixed p v c cs ds (r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r165ShellPlane p v c cs ds x y)) =
      omegaHaarCompletion_neg p (r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r165ShellMixed p v c cs ds (r165ShellPlane p v c cs ds x y))) := by
  rw [r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,
    r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,r165ShellPlane_reflection p v c cs ds hc hd he h2 h3]
  have h := r165HalfPlane_neg p (r164MarkedShellProjector p v cs)
    (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds) (r165ShellMode p v c cs) y (-x)
  change omegaHaarCompletion_neg p (r165ShellPlane p v c cs ds y (-x)) = _ at h
  rw [neg_neg] at h
  exact h.symm

theorem r165ShellPlane_coordinates_injective (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (x y x' y' : TreeR QStar) (hh : r165ShellPlane p v c cs ds x y = r165ShellPlane p v c cs ds x' y') : x = x' ∧ y = y' :=
  r165HalfPlane_coordinates_injective p _ _ (r164MarkedShellProjector_selfAdjoint p v cs)
    (r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero v c) ds) _
    (r164MarkedShellProjector_idem p v cs hc _) (r165ShellMode_product p v c cs ds hc hd he h2 h3)
    (r164MarkedShellProjector_idem p (omegaStep TreeN.zero v c) ds hd _)
    (r164BinaryShell_mode_nonzero p v c cs hc he h2) x y x' y' hh

theorem r165ShellPlane_reflection_square (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ProjectorReflection p (r164MarkedShellProjector p v cs)
      (r165ProjectorReflection p (r164MarkedShellProjector p v cs) (r165ShellPlane p v c cs ds x y)) =
      r165ShellPlane p v c cs ds x y := by
  rw [r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,neg_neg]

theorem r165ShellPlane_complex_four (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) (x y : TreeR QStar) :
    r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds (r165ShellComplex p v c cs ds
      (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds x y)))) = r165ShellPlane p v c cs ds x y := by
  rw [r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,
    r165ShellPlane_complex p v c cs ds hc hd he h2 h3,r165ShellPlane_complex p v c cs ds hc hd he h2 h3,neg_neg,neg_neg]

end Rootless
end LocalStar
