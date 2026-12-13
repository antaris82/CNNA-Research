import Rootless_Global.G672HaarDefectThreshold
import Rootless_Global.G637HaarRotationCoordinates

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r179ComplexForm (p : OmegaNode TreeN.zero) (S F : R165Endo p) (U V : R174Vector p) : r173RotationCoord :=
  (omegaHaarCompletion_pair p U (S V),omegaHaarCompletion_pair p U (F V))

def r179ComplexScale (n : R175Scalar) (q : r173RotationCoord) : r173RotationCoord := (n*q.1,n*q.2)

theorem r179MarkedPlane_pair (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs=TreeN.succ TreeN.one) (h3 : countL ds=TreeN.succ (TreeN.succ TreeN.one))
    (x y s t : R175Scalar) :
    omegaHaarCompletion_pair p (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t)=
      omegaHaarCompletion_pair p (r165ShellMode p v c cs) (r165ShellMode p v c cs)*(x*s+y*t) := by
  let A := r165ShellMode p v c cs
  let P := r164MarkedShellProjector p v cs
  let Q := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds
  let B := r165ShellComplex p v c cs ds A
  have hP := r164MarkedShellProjector_selfAdjoint p v cs
  have hQ := r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero v c) ds
  have hA : P A=A := r164MarkedShellProjector_idem p v cs hc _
  have hangle : P (Q A)=omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) A :=
    r165ShellMode_product p v c cs ds hc hd he h2 h3
  have hB : omegaHaarCompletion_pair p B B=omegaHaarCompletion_pair p A A :=
    r165HalfMode_complex_pair p P Q hP hQ A hA hangle (r164MarkedShellProjector_idem p _ ds hd _)
  have ho : omegaHaarCompletion_pair p B A=𝟘 :=
    (omegaHaarCompletion_pair_comm p B A).trans (r165HalfMode_orthogonal p P Q hP hQ A)
  change omegaHaarCompletion_pair p (r169Frame p A B x y) (r169Frame p A B s t)=_
  rw [r169Frame_pair p A B _ _ rfl hB ho,← left_distrib]

theorem r179Marked_complex_form (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs=TreeN.succ TreeN.one) (h3 : countL ds=TreeN.succ (TreeN.succ TreeN.one))
    (x y s t : R175Scalar) :
    r179ComplexForm p (r165ProjectorReflection p (r164MarkedShellProjector p v cs)) (r165ShellMixed p v c cs ds)
      (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t)=
      r179ComplexScale (omegaHaarCompletion_pair p (r165ShellMode p v c cs) (r165ShellMode p v c cs)) (r173RotationMul (x,y) (s,t)) := by
  unfold r179ComplexForm r179ComplexScale r173RotationMul
  rw [r165ShellPlane_reflection p v c cs ds hc hd he h2 h3,r165ShellPlane_mixed p v c cs ds hc hd he h2 h3,
    r179MarkedPlane_pair p v c cs ds hc hd he h2 h3,r179MarkedPlane_pair p v c cs ds hc hd he h2 h3,
    mul_neg,add_comm (x*t) (y*s)] <;> rfl

theorem r179Complex_i_mul (q : r173RotationCoord) : r173RotationMul (𝟘,𝟙) q=(-q.2,q.1) := by
  unfold r173RotationMul
  simp only [zero_mul,one_mul,zero_add,add_zero]

theorem r179ComplexScale_i (n : R175Scalar) (q : r173RotationCoord) :
    r179ComplexScale n (r173RotationMul (𝟘,𝟙) q)=r173RotationMul (𝟘,𝟙) (r179ComplexScale n q) := by
  rw [r179Complex_i_mul,r179Complex_i_mul]
  unfold r179ComplexScale
  rw [mul_neg]

theorem r179Marked_complex_linear_right (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs=TreeN.succ TreeN.one) (h3 : countL ds=TreeN.succ (TreeN.succ TreeN.one))
    (x y s t : R175Scalar) :
    r179ComplexForm p (r165ProjectorReflection p (r164MarkedShellProjector p v cs)) (r165ShellMixed p v c cs ds)
      (r165ShellPlane p v c cs ds x y) (r165ShellComplex p v c cs ds (r165ShellPlane p v c cs ds s t))=
    r173RotationMul (𝟘,𝟙) (r179ComplexForm p (r165ProjectorReflection p (r164MarkedShellProjector p v cs)) (r165ShellMixed p v c cs ds)
      (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t)) := by
  rw [r165ShellPlane_complex p v c cs ds hc hd he h2 h3,
    r179Marked_complex_form p v c cs ds hc hd he h2 h3,r179Marked_complex_form p v c cs ds hc hd he h2 h3]
  rw [← r179Complex_i_mul (s,t),← r173Rotation_mul_assoc,r173Rotation_mul_comm (x,y) (𝟘,𝟙),
    r173Rotation_mul_assoc,r179ComplexScale_i]

theorem r179Marked_complex_symmetric (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs=TreeN.succ TreeN.one) (h3 : countL ds=TreeN.succ (TreeN.succ TreeN.one))
    (x y s t : R175Scalar) :
    r179ComplexForm p (r165ProjectorReflection p (r164MarkedShellProjector p v cs)) (r165ShellMixed p v c cs ds)
      (r165ShellPlane p v c cs ds x y) (r165ShellPlane p v c cs ds s t)=
    r179ComplexForm p (r165ProjectorReflection p (r164MarkedShellProjector p v cs)) (r165ShellMixed p v c cs ds)
      (r165ShellPlane p v c cs ds s t) (r165ShellPlane p v c cs ds x y) := by
  rw [r179Marked_complex_form p v c cs ds hc hd he h2 h3,r179Marked_complex_form p v c cs ds hc hd he h2 h3,
    r173Rotation_mul_comm (x,y) (s,t)]

end Rootless
end LocalStar
