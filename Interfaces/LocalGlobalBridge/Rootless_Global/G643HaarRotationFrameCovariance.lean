import Rootless_Global.G642HaarRotationNormalForm

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r174FrameTransfer_rotation_intertwines (p : OmegaNode TreeN.zero) (A B C D : R174Vector p)
    (hE : r170OrthonormalFrame p A B) (hF : r170OrthonormalFrame p C D)
    (q : r173RotationCoord) (x y : TreeR QStar) :
    r170FlatTransfer p A B C D (r173RotationAction p A B q (r169Frame p A B x y))=
      r173RotationAction p C D q (r170FlatTransfer p A B C D (r169Frame p A B x y)) := by
  rw [r173RotationAction_coordinates p A B q hE,r170FlatTransfer_coordinates p A B C D hE,
    r170FlatTransfer_coordinates p A B C D hE,r173RotationAction_coordinates p C D q hF]

theorem r174FrameTransfer_rotation_conjugate (p : OmegaNode TreeN.zero) (A B C D : R174Vector p)
    (hE : r170OrthonormalFrame p A B) (hF : r170OrthonormalFrame p C D)
    (q : r173RotationCoord) (x y : TreeR QStar) :
    r170FlatTransfer p A B C D (r173RotationAction p A B q (r170FlatTransfer p C D A B (r169Frame p C D x y)))=
      r173RotationAction p C D q (r169Frame p C D x y) := by
  rw [r170FlatTransfer_coordinates p C D A B hF,r174FrameTransfer_rotation_intertwines p A B C D hE hF,
    r170FlatTransfer_coordinates p A B C D hE]

theorem r174AmbientRotation_samePlane_comm (p : OmegaNode TreeN.zero) (A B U : R174Vector p)
    (h : r170OrthonormalFrame p A B) (q s : r173RotationCoord) :
    r174AmbientRotation p A B q (r174AmbientRotation p A B s U)=
      r174AmbientRotation p A B s (r174AmbientRotation p A B q U) := by
  rw [r174AmbientRotation_comp p A B U h,r174AmbientRotation_comp p A B U h,r173Rotation_mul_comm q s]

theorem r174Holonomy_positiveFrame_rotation (p v : OmegaNode TreeN.zero) (c : TreeN)
    (M : r173Marking c) (A B : R174Vector p) (h : r170OrthonormalFrame p A B)
    (hmem : ∀ U, r171FrameMember p A B U ↔ r173MarkingMember p v c M U)
    (harea : ∀ x y s t : TreeR QStar,
      r173PositiveArea p v c M (r169Frame p A B x y) (r169Frame p A B s t) ↔ 𝟘 < x*t + -(y*s))
    (H : R174Vector p → R174Vector p) (hH : r173Holonomy p v c M H) :
    ∃ q : r173RotationCoord, r173RotationUnit q ∧ ∀ x y : TreeR QStar,
      H (r169Frame p A B x y)=r173RotationAction p A B q (r169Frame p A B x y) := by
  obtain ⟨I,hpath,hagree⟩ := hH
  let T := r173PlaneIso_reframe p (r173MarkingA p v c M) (r173MarkingB p v c M)
    (r173MarkingA p v c M) (r173MarkingB p v c M) A B A B I hmem hmem
  have hA : r171FrameMember p A B A := ⟨𝟙,𝟘,(r169Frame_first p A B).symm⟩
  have hB : r171FrameMember p A B B := ⟨𝟘,𝟙,(r169Frame_second p A B).symm⟩
  obtain ⟨a,b,ha⟩ := T.forward_mem A hA
  obtain ⟨d,e,hb⟩ := T.forward_mem B hB
  have hpos : (𝟘 : TreeR QStar) < 𝟙*𝟙 + -(𝟘*𝟘) := by
    rw [mul_one,mul_zero,neg_zero,add_zero]
    exact TreeR.ofQ_lt_ofQ (zero_lt_one (K := QStar))
  have hp := (harea 𝟙 𝟘 𝟘 𝟙).mpr hpos
  rw [r169Frame_first,r169Frame_second] at hp
  have hh := (r173MarkingPath_orientation p v c M M I hpath A B ((hmem A).mp hA) ((hmem B).mp hB)).mp hp
  change r173PositiveArea p v c M (T.forward A) (T.forward B) at hh
  rw [ha,hb] at hh
  obtain ⟨q,hq,hcoord⟩ := r174OrientedPlaneIso_rotation p A B h T
    ⟨a,b,d,e,ha,hb,(harea a b d e).mp hh⟩
  refine ⟨q,hq,?_⟩
  intro x y
  exact (hagree _ ((hmem _).mp ⟨x,y,rfl⟩)).trans (hcoord x y)

end Rootless
end LocalStar
