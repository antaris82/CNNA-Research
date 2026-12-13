import Rootless_Global.G677HaarCliffordFormPencil

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

theorem run3MarkedConjugation (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one)
    (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (x y s t : R175Scalar) :
    r179HermitianForm p (r165ShellComplex p v c cs ds)
        (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t) =
      r179ComplexForm p (r165ProjectorReflection p (r164MarkedShellProjector p v cs))
        (r165ShellMixed p v c cs ds)
        (r165ProjectorReflection p (r164MarkedShellProjector p v cs)
          (r165ShellPlane p v c cs ds x y))
        (r165ShellPlane p v c cs ds s t) := by
  rw [r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,
    r179Marked_hermitian_form p v c cs ds hc hd he h2 h3,
    r179Marked_complex_form p v c cs ds hc hd he h2 h3]

#check @run3MarkedConjugation
#print axioms run3MarkedConjugation

end LocalStar.Rootless
