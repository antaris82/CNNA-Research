import Rootless_Global.G639HaarAmbientRotation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r174SquareSum_zero (x y : TreeR QStar) (h : x*x+y*y=𝟘) : x=𝟘 ∧ y=𝟘 := by
  have h1 := TreeR.add_le_add_left (x*x) (omegaReal_square_nonneg y)
  rw [add_zero,h] at h1
  have h2 := TreeR.add_le_add_right (y*y) (omegaReal_square_nonneg x)
  rw [zero_add,h] at h2
  exact ⟨(omegaReal_square_eq_zero_iff x).mp (TreeR.le_antisymm h1 (omegaReal_square_nonneg x)),
    (omegaReal_square_eq_zero_iff y).mp (TreeR.le_antisymm h2 (omegaReal_square_nonneg y))⟩

theorem r174Rotation_cos_ne_one (q : r173RotationCoord) (hq : r173RotationUnit q)
    (hn : q≠r173RotationOne) : q.1≠𝟙 := by
  intro he
  change q.1*q.1+q.2*q.2=𝟙 at hq
  rw [he,mul_one] at hq
  have hz : q.2*q.2=𝟘 := CRing.add_left_cancel (hq.trans (add_zero (𝟙 : TreeR QStar)).symm)
  exact hn (Prod.ext he ((omegaReal_square_eq_zero_iff _).mp hz))

theorem r174Rotation_fixed_zero (q : r173RotationCoord) (hn : q≠r173RotationOne)
    (x y : TreeR QStar) (he : r173RotationMul q (x,y)=(x,y)) : x=𝟘 ∧ y=𝟘 := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change q.1*x + -(q.2*y)=x at h1
  change q.2*x+q.1*y=y at h2
  let r : r173RotationCoord := (q.1 + -𝟙,q.2)
  have hprod : r173RotationMul r (x,y)=(𝟘,𝟘) := by
    apply Prod.ext
    · change (q.1 + -𝟙)*x + -(q.2*y)=𝟘
      rw [right_distrib,neg_mul,one_mul,add_assoc,add_comm (-x) (-(q.2*y)),← add_assoc,h1,add_neg_cancel]
    · change q.2*x+(q.1 + -𝟙)*y=𝟘
      rw [right_distrib,neg_mul,one_mul,← add_assoc,h2,add_neg_cancel]
  have hr : r173RotationNorm r≠𝟘 := by
    intro hz
    obtain ⟨ha,hb⟩ := r174SquareSum_zero (q.1 + -𝟙) q.2 hz
    exact hn (Prod.ext (CRing.eq_of_add_neg_eq_zero ha) hb)
  have hnorm := r173Rotation_norm_mul r (x,y)
  rw [hprod] at hnorm
  change (𝟘 : TreeR QStar)*𝟘+𝟘*𝟘=r173RotationNorm r*r173RotationNorm (x,y) at hnorm
  simp only [zero_mul,add_zero] at hnorm
  exact r174SquareSum_zero x y (TreeR.eq_zero_of_mul_eq_zero_of_ne hr hnorm.symm)

theorem r174AmbientRotation_fixed_coords (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q : r173RotationCoord) (hn : q≠r173RotationOne)
    (he : r174AmbientRotation p A B q U=U) :
    omegaHaarCompletion_pair p U A=𝟘 ∧ omegaHaarCompletion_pair p U B=𝟘 := by
  have hc := r174AmbientRotation_coord p A B U h q
  rw [he] at hc
  exact r174Rotation_fixed_zero q hn _ _ hc.symm

theorem r174AmbientRotation_cross_noncommute (p : OmegaNode TreeN.zero) (A B C D : R174Vector p)
    (hE : r170OrthonormalFrame p A B) (hF : r170OrthonormalFrame p C D)
    (r : TreeR QStar) (hac : omegaHaarCompletion_pair p A C=r)
    (hbc : omegaHaarCompletion_pair p B C=𝟘) (had : omegaHaarCompletion_pair p A D=𝟘)
    (hr : r≠𝟘) (hr2 : (𝟙 : TreeR QStar) + -(r*r)≠𝟘)
    (q s : r173RotationCoord) (hq : r173RotationUnit q) (hnq : q≠r173RotationOne) (hns : s≠r173RotationOne) :
    let U := r168Residual p A C r
    r174AmbientRotation p A B q (r174AmbientRotation p C D s U) ≠
      r174AmbientRotation p C D s (r174AmbientRotation p A B q U) := by
  dsimp only
  let U := r168Residual p A C r
  have hca := (omegaHaarCompletion_pair_comm p C A).trans hac
  have hcb := (omegaHaarCompletion_pair_comm p C B).trans hbc
  have hcd := (omegaHaarCompletion_pair_comm p C D).trans hF.2.2
  have hUC : omegaHaarCompletion_pair p U C=𝟘 := by
    unfold U
    rw [r168Residual_pair,hac,hF.1,mul_one,add_neg_cancel]
  have hUD : omegaHaarCompletion_pair p U D=𝟘 := by
    unfold U
    rw [r168Residual_pair,had,hcd,mul_zero,neg_zero,add_zero]
  have hUA : omegaHaarCompletion_pair p U A=𝟙 + -(r*r) := by
    unfold U
    rw [r168Residual_pair,hE.1,hca]
  have hUB : omegaHaarCompletion_pair p U B=𝟘 := by
    have hab := (omegaHaarCompletion_pair_comm p A B).trans hE.2.2
    unfold U
    rw [r168Residual_pair,hab,hcb,mul_zero,neg_zero,add_zero]
  have hg := r174AmbientRotation_fixed_of_orthogonal p C D U s hUC hUD
  intro he
  change r174AmbientRotation p A B q (r174AmbientRotation p C D s U)=
    r174AmbientRotation p C D s (r174AmbientRotation p A B q U) at he
  rw [hg] at he
  have ht := (r174AmbientRotation_fixed_coords p C D (r174AmbientRotation p A B q U) hF s hns he.symm).1
  unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction at ht
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left,hUC,hUA,hUB,
    r169Frame_pair_left,r169Frame_pair_left,hac,hbc] at ht
  simp only [mul_zero,neg_zero,add_zero,zero_add] at ht
  have ht' : ((q.1 + -𝟙)*(𝟙 + -(r*r)))*r=𝟘 := by
    rw [right_distrib,neg_mul,one_mul,right_distrib,neg_mul,add_comm]
    exact ht
  have hq1 : q.1 + -𝟙≠𝟘 := fun hz => r174Rotation_cos_ne_one q hq hnq (CRing.eq_of_add_neg_eq_zero hz)
  exact (TreeR.mul_ne_zero' (TreeR.mul_ne_zero' hq1 hr2) hr) ht'

end Rootless
end LocalStar
