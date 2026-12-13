import Rootless_Global.G676HaarResponseFormPencil

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r179HermitianForm (p : OmegaNode TreeN.zero) (J : R165Endo p) (U V : R174Vector p) : r173RotationCoord :=
  (omegaHaarCompletion_pair p U V,omegaHaarCompletion_pair p (J U) V)

theorem r179Marked_hermitian_form (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs=TreeN.succ TreeN.one) (h3 : countL ds=TreeN.succ (TreeN.succ TreeN.one))
    (x y s t : R175Scalar) :
    r179HermitianForm p (r165ShellComplex p v c cs ds) (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t)=
      r179ComplexScale (omegaHaarCompletion_pair p (r165ShellMode p v c cs) (r165ShellMode p v c cs)) (r173RotationMul (x,-y) (s,t)) := by
  unfold r179HermitianForm r179ComplexScale r173RotationMul
  rw [r165ShellPlane_complex p v c cs ds hc hd he h2 h3,
    r179MarkedPlane_pair p v c cs ds hc hd he h2 h3,r179MarkedPlane_pair p v c cs ds hc hd he h2 h3]
  simp only [neg_mul,neg_neg]

def r179CliffordForm (p : OmegaNode TreeN.zero) (S F : R165Endo p) (a b c : R175Scalar) (U V : R174Vector p) : R175Scalar :=
  a*omegaHaarCompletion_pair p U V + (b*(r179ComplexForm p S F U V).1+c*(r179ComplexForm p S F U V).2)

theorem r179CliffordForm_cert : polyCheck
    (vv i0*(vv i3*(vv i4*vv i6+vv i5*vv i7))+(vv i1*(vv i3*(vv i4*vv i6 + -(vv i5*vv i7)))+vv i2*(vv i3*(vv i5*vv i6+vv i4*vv i7))))
    (vv i3*((((vv i0+vv i1)*vv i4)*vv i6+vv i2*(vv i4*vv i7+vv i5*vv i6))+(((vv i0 + -vv i1)*vv i5)*vv i7)))=true := by decide +kernel

theorem r179Marked_clifford_form (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs=TreeN.succ TreeN.one) (h3 : countL ds=TreeN.succ (TreeN.succ TreeN.one))
    (a b f x y s t : R175Scalar) :
    r179CliffordForm p (r165ProjectorReflection p (r164MarkedShellProjector p v cs)) (r165ShellMixed p v c cs ds)
      a b f (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t)=
      omegaHaarCompletion_pair p (r165ShellMode p v c cs) (r165ShellMode p v c cs)*
        (((a+b)*x*s+f*(x*t+y*s))+(a + -b)*y*t) := by
  unfold r179CliffordForm
  rw [r179MarkedPlane_pair p v c cs ds hc hd he h2 h3,r179Marked_complex_form p v c cs ds hc hd he h2 h3]
  exact polyCheck_sound (lookup [a,b,f,omegaHaarCompletion_pair p (r165ShellMode p v c cs) (r165ShellMode p v c cs),x,y,s,t]) r179CliffordForm_cert

theorem r179CliffordDet_cert : polyCheck ((vv i0+vv i1)*(vv i0 + -vv i1) + -(vv i2*vv i2))
    (vv i0*vv i0 + -(vv i1*vv i1+vv i2*vv i2))=true := by decide +kernel

theorem r179CliffordDet (a b c : R175Scalar) :
    (a+b)*(a + -b) + -(c*c)=a*a + -(b*b+c*c) :=
  polyCheck_sound (lookup [a,b,c]) r179CliffordDet_cert

end Rootless
end LocalStar
