import Rootless_Global.G655HaarUnaryBivectorLie

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r176ScaledFrame_coordinates (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (r s x y : R175Scalar) :
    r169Frame p (omegaHaarCompletion_scale p r A) (omegaHaarCompletion_scale p s B) x y=
      r169Frame p A B (x*r) (y*s) := by
  unfold r169Frame
  rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]

theorem r176PositiveResidual_coordinates (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (m r s x y : R175Scalar) :
    r169Frame p (omegaHaarCompletion_scale p r A)
      (omegaHaarCompletion_scale p s (r168Residual p B A m)) x y =
      r169Frame p A B (x*r + -(m*(y*s))) (y*s) := by
  rw [r176ScaledFrame_coordinates,r169Frame_fromResidual,r169Frame_swap]

theorem r176PositiveResidual_member (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (m r s i j : R175Scalar) (hi : i*r=𝟙) (hj : j*s=𝟙) (U : R174Vector p) :
    r171FrameMember p (omegaHaarCompletion_scale p r A)
      (omegaHaarCompletion_scale p s (r168Residual p B A m)) U ↔ r171FrameMember p A B U := by
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨x*r + -(m*(y*s)),y*s,?_⟩
    rw [h,r176PositiveResidual_coordinates]
  · rintro ⟨x,y,h⟩
    refine ⟨(x+m*y)*i,y*j,?_⟩
    rw [h,r176PositiveResidual_coordinates,mul_assoc (x+m*y) i r,hi,mul_one,mul_assoc y j s,hj,mul_one,
      add_assoc,add_neg_cancel,add_zero]

theorem r176PositiveResidual_area_cert :
    polyCheck ((vv i0*vv i4 + -(vv i6*(vv i1*vv i5)))*(vv i3*vv i5) +
      -((vv i1*vv i5)*(vv i2*vv i4 + -(vv i6*(vv i3*vv i5)))))
      ((vv i4*vv i5)*(vv i0*vv i3 + -(vv i1*vv i2)))=true := by decide +kernel

theorem r176PositiveResidual_area (x y z w r s m : R175Scalar) :
    r173OrientedArea (x*r + -(m*(y*s))) (y*s) (z*r + -(m*(w*s))) (w*s)=
      (r*s)*r173OrientedArea x y z w :=
  polyCheck_sound (lookup [x,y,z,w,r,s,m]) r176PositiveResidual_area_cert

theorem r176Marked_positiveFrame_exists (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) :
    ∃ A B : R174Vector p, r170OrthonormalFrame p A B ∧
      (∀ U, r171FrameMember p A B U ↔ r173MarkingMember p v c M U) ∧
      (∀ x y s t : R175Scalar, r173PositiveArea p v c M (r169Frame p A B x y) (r169Frame p A B s t) ↔
        𝟘 < x*t + -(y*s)) := by
  let a := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal M.left
  let m := (𝟙 : R175Scalar) + -r164MarkedShellReciprocal M.right
  let u := m*(𝟙 + -(a*m))
  let A := r173MarkingA p v c M
  let B := r173MarkingB p v c M
  obtain ⟨r,hr,hrn⟩ := r174NormalizeWeight_exists M.left M.left_pos
  obtain ⟨s,hs,hsn⟩ := r174NormalizeResidual_exists M.left M.right M.right_pos
  obtain ⟨hA,hX,hXX⟩ := r168Marked_diagonal_target p v c M.left M.right M.left_nodup M.right_nodup M.marked
  have hF : r170OrthonormalFrame p (omegaHaarCompletion_scale p r A)
      (omegaHaarCompletion_scale p s (r168Residual p B A m)) :=
    r170NormalizeFrame p A _ a u r s hA hXX hX hrn hsn
  let i := r*a
  let j := s*u
  have hi : i*r=𝟙 := by
    unfold i
    rw [mul_right_comm r a r,hrn]
  have hj : j*s=𝟙 := by
    unfold j
    rw [mul_right_comm s u s,hsn]
  have hi' : 𝟘 < i := by
    unfold i a
    rw [r168MarkedWeight_real]
    exact TreeR.mul_pos hr (TreeR.ofQ_lt_ofQ (r168WeightQ_pos _ M.left_pos))
  have hj' : 𝟘 < j := by
    unfold j u m a
    rw [r168MarkedResidual_real]
    exact TreeR.mul_pos hs (TreeR.ofQ_lt_ofQ (r168ResidualWeightQ_pos _ _ M.right_pos))
  have hinv : (i*j)*(r*s)=𝟙 := by
    calc
      _ = (i*r)*(j*s) := by rw [mul_assoc,mul_left_comm j r s,← mul_assoc]
      _ = _ := by rw [hi,hj,one_mul]
  refine ⟨omegaHaarCompletion_scale p r A,omegaHaarCompletion_scale p s (r168Residual p B A m),hF,?_,?_⟩
  · intro U
    exact r176PositiveResidual_member p A B m r s i j hi hj U
  · intro x y z w
    rw [r176PositiveResidual_coordinates,r176PositiveResidual_coordinates]
    change r173PositiveArea p v c M (r173MarkingFrame p v c M _ _) (r173MarkingFrame p v c M _ _) ↔ _
    rw [r173MarkedArea_coordinates,r176PositiveResidual_area]
    exact r173PositiveScale_iff (r*s) (i*j) _ (TreeR.mul_pos hr hs) (TreeR.mul_pos hi' hj') hinv

theorem r176Marked_holonomy_rotation (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) :
    ∃ A B : R174Vector p, r170OrthonormalFrame p A B ∧
      (∀ U, r171FrameMember p A B U ↔ r173MarkingMember p v c M U) ∧
      ∀ H : R165Endo p, r173Holonomy p v c M H →
        ∃ q : r173RotationCoord, r173RotationUnit q ∧ ∀ x y : R175Scalar,
          H (r169Frame p A B x y)=r173RotationAction p A B q (r169Frame p A B x y) := by
  obtain ⟨A,B,hF,hmem,harea⟩ := r176Marked_positiveFrame_exists p v c M
  exact ⟨A,B,hF,hmem,fun H hH => r174Holonomy_positiveFrame_rotation p v c M A B hF hmem harea H hH⟩

end Rootless
end LocalStar
