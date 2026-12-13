import Rootless_Global.G638HaarMarkingOrientation

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

abbrev R174Vector (p : OmegaNode TreeN.zero) := OmegaHaarNamedEnergyCompletion p

def r174PlaneProjection (p : OmegaNode TreeN.zero) (A B U : R174Vector p) :=
  r169Frame p A B (omegaHaarCompletion_pair p U A) (omegaHaarCompletion_pair p U B)

def r174PlaneComplement (p : OmegaNode TreeN.zero) (A B U : R174Vector p) :=
  omegaHaarCompletion_difference p U (r174PlaneProjection p A B U)

def r174AmbientRotation (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (q : r173RotationCoord) (U : R174Vector p) :=
  omegaHaarCompletion_add p (r174PlaneComplement p A B U) (r173RotationAction p A B q U)

theorem r174Frame_coord (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    omegaHaarCompletion_pair p (r169Frame p A B x y) A=x ∧
    omegaHaarCompletion_pair p (r169Frame p A B x y) B=y := by
  have ho := (omegaHaarCompletion_pair_comm p A B).trans h.2.2
  constructor
  · rw [r169Frame_pair_left,h.1,h.2.2,mul_one,mul_zero,add_zero]
  · rw [r169Frame_pair_left,ho,h.2.1,mul_zero,mul_one,zero_add]

theorem r174Complement_coord (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) :
    omegaHaarCompletion_pair p (r174PlaneComplement p A B U) A=𝟘 ∧
    omegaHaarCompletion_pair p (r174PlaneComplement p A B U) B=𝟘 := by
  obtain ⟨ha,hb⟩ := r174Frame_coord p A B h (omegaHaarCompletion_pair p U A) (omegaHaarCompletion_pair p U B)
  unfold r174PlaneComplement r174PlaneProjection
  constructor
  · rw [omegaHaarCompletion_pair_difference_left,ha,add_neg_cancel]
  · rw [omegaHaarCompletion_pair_difference_left,hb,add_neg_cancel]

theorem r174Complement_frame (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) (x y : TreeR QStar) :
    omegaHaarCompletion_pair p (r174PlaneComplement p A B U) (r169Frame p A B x y)=𝟘 := by
  obtain ⟨ha,hb⟩ := r174Complement_coord p A B U h
  rw [r169Frame_pair_right,ha,hb,mul_zero,mul_zero,add_zero]

theorem r174AmbientRotation_coord (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q : r173RotationCoord) :
    (omegaHaarCompletion_pair p (r174AmbientRotation p A B q U) A,
     omegaHaarCompletion_pair p (r174AmbientRotation p A B q U) B)=
    r173RotationMul q (omegaHaarCompletion_pair p U A,omegaHaarCompletion_pair p U B) := by
  obtain ⟨ha,hb⟩ := r174Complement_coord p A B U h
  obtain ⟨hc,hd⟩ := r174Frame_coord p A B h
    (q.1*omegaHaarCompletion_pair p U A + -(q.2*omegaHaarCompletion_pair p U B))
    (q.2*omegaHaarCompletion_pair p U A+q.1*omegaHaarCompletion_pair p U B)
  apply Prod.ext
  · change omegaHaarCompletion_pair p (r174AmbientRotation p A B q U) A = _
    unfold r174AmbientRotation r173RotationAction
    rw [omegaHaarCompletion_pair_add_left,ha,zero_add,hc] <;> rfl
  · change omegaHaarCompletion_pair p (r174AmbientRotation p A B q U) B = _
    unfold r174AmbientRotation r173RotationAction
    rw [omegaHaarCompletion_pair_add_left,hb,zero_add,hd] <;> rfl

theorem r174AmbientRotation_one (p : OmegaNode TreeN.zero) (A B U : R174Vector p) :
    r174AmbientRotation p A B r173RotationOne U=U := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction r173RotationOne
  simp only [one_mul,zero_mul,neg_zero,add_zero,zero_add]
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,LocalStar.sub_add_cancel']

theorem r174AmbientRotation_fixed_of_orthogonal (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (q : r173RotationCoord) (ha : omegaHaarCompletion_pair p U A=𝟘)
    (hb : omegaHaarCompletion_pair p U B=𝟘) : r174AmbientRotation p A B q U=U := by
  apply omegaHaarCompletion_pair_ext p
  intro V
  unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection r173RotationAction
  rw [ha,hb]
  simp only [mul_zero,neg_zero,add_zero]
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,LocalStar.sub_add_cancel']

theorem r174AmbientRotation_onFrame (p : OmegaNode TreeN.zero) (A B : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q : r173RotationCoord) (x y : TreeR QStar) :
    r174AmbientRotation p A B q (r169Frame p A B x y)=
      r173RotationAction p A B q (r169Frame p A B x y) := by
  obtain ⟨ha,hb⟩ := r174Frame_coord p A B h x y
  unfold r174AmbientRotation r174PlaneComplement r174PlaneProjection
  rw [ha,hb,(omegaHaarCompletion_difference_zero_iff p (r169Frame p A B x y) (r169Frame p A B x y)).mpr rfl,omegaHaarCompletion_zero_add]

theorem r174AmbientRotation_pair (p : OmegaNode TreeN.zero) (A B U V : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q : r173RotationCoord) (hq : r173RotationUnit q) :
    omegaHaarCompletion_pair p (r174AmbientRotation p A B q U) (r174AmbientRotation p A B q V)=
      omegaHaarCompletion_pair p U V := by
  let x := omegaHaarCompletion_pair p U A
  let y := omegaHaarCompletion_pair p U B
  let s := omegaHaarCompletion_pair p V A
  let t := omegaHaarCompletion_pair p V B
  have expand (r : r173RotationCoord) (hr : r173RotationUnit r) :
      omegaHaarCompletion_pair p (r174AmbientRotation p A B r U) (r174AmbientRotation p A B r V)=
      omegaHaarCompletion_pair p (r174PlaneComplement p A B U) (r174PlaneComplement p A B V)+(x*s+y*t) := by
    unfold r174AmbientRotation r173RotationAction
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right]
    change (omegaHaarCompletion_pair p (r174PlaneComplement p A B U) (r174PlaneComplement p A B V)+
      omegaHaarCompletion_pair p (r174PlaneComplement p A B U) (r169Frame p A B (r.1*s + -(r.2*t)) (r.2*s+r.1*t)))+
      (omegaHaarCompletion_pair p (r169Frame p A B (r.1*x + -(r.2*y)) (r.2*x+r.1*y)) (r174PlaneComplement p A B V)+
      omegaHaarCompletion_pair p (r169Frame p A B (r.1*x + -(r.2*y)) (r.2*x+r.1*y))
        (r169Frame p A B (r.1*s + -(r.2*t)) (r.2*s+r.1*t)))= _
    rw [r174Complement_frame p A B U h,omegaHaarCompletion_pair_comm p (r169Frame p A B _ _) (r174PlaneComplement p A B V),
      r174Complement_frame p A B V h,add_zero,zero_add,r169Frame_pair p A B 𝟙 𝟙 h.1 h.2.1 h.2.2]
    simp only [one_mul]
    rw [r173Rotation_dot_identity]
    change _ + r173RotationNorm r*(x*s+y*t)=_
    rw [hr,one_mul]
  have h1 := expand r173RotationOne r173Rotation_one_unit
  rw [r174AmbientRotation_one,r174AmbientRotation_one] at h1
  exact (expand q hq).trans h1.symm

theorem r174AmbientRotation_complement (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q : r173RotationCoord) :
    r174PlaneComplement p A B (r174AmbientRotation p A B q U)=r174PlaneComplement p A B U := by
  have hc := r174AmbientRotation_coord p A B U h q
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  change omegaHaarCompletion_pair p (r174AmbientRotation p A B q U) A = _ at h1
  change omegaHaarCompletion_pair p (r174AmbientRotation p A B q U) B = _ at h2
  apply omegaHaarCompletion_pair_ext p
  intro V
  unfold r174PlaneComplement r174PlaneProjection
  rw [h1,h2]
  unfold r174AmbientRotation
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  change _ + omegaHaarCompletion_pair p V (r173RotationAction p A B q U) +
    -omegaHaarCompletion_pair p V (r173RotationAction p A B q U)=_
  rw [add_assoc,add_neg_cancel,add_zero]
  rfl

theorem r174AmbientRotation_comp (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q r : r173RotationCoord) :
    r174AmbientRotation p A B q (r174AmbientRotation p A B r U)=
    r174AmbientRotation p A B (r173RotationMul q r) U := by
  have hc := r174AmbientRotation_coord p A B U h r
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  change omegaHaarCompletion_pair p (r174AmbientRotation p A B r U) A = _ at h1
  change omegaHaarCompletion_pair p (r174AmbientRotation p A B r U) B = _ at h2
  change omegaHaarCompletion_add p (r174PlaneComplement p A B (r174AmbientRotation p A B r U))
    (r173RotationAction p A B q (r174AmbientRotation p A B r U)) = _
  rw [r174AmbientRotation_complement p A B U h r]
  unfold r173RotationAction
  rw [h1,h2]
  change omegaHaarCompletion_add p (r174PlaneComplement p A B U)
    (r169Frame p A B (r173RotationMul q (r173RotationMul r (omegaHaarCompletion_pair p U A,omegaHaarCompletion_pair p U B))).1
      (r173RotationMul q (r173RotationMul r (omegaHaarCompletion_pair p U A,omegaHaarCompletion_pair p U B))).2)=_
  rw [← r173Rotation_mul_assoc] <;> rfl

theorem r174AmbientRotation_inverse (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q : r173RotationCoord) (hq : r173RotationUnit q) :
    r174AmbientRotation p A B (r173RotationInv q) (r174AmbientRotation p A B q U)=U := by
  rw [r174AmbientRotation_comp p A B U h,r173Rotation_mul_comm (r173RotationInv q) q,
    r173Rotation_mul_inv q hq,r174AmbientRotation_one]

end Rootless
end LocalStar
