import Rootless_Global.G669HaarMarkedSectorCompression
import Rootless_Global.G659HaarTwistedLieBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r179Compression (p : OmegaNode TreeN.zero) (E M : R165Endo p) (U : R174Vector p) :=
  E (M U)

def r179Leak (p : OmegaNode TreeN.zero) (E M : R165Endo p) (U : R174Vector p) :=
  omegaHaarCompletion_difference p (M U) (E (M U))

def r179Defect (p : OmegaNode TreeN.zero) (M : R165Endo p) (U V : R174Vector p) : R175Scalar :=
  omegaHaarCompletion_pair p U (M V) + -omegaHaarCompletion_pair p (M U) (M V)

theorem r179Projected_pair (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U V : R174Vector p) :
    omegaHaarCompletion_pair p (P U) (P V)=omegaHaarCompletion_pair p U (P V) := by
  rw [hP U (P V),hi V]

theorem r179Projection_split_pair (p : OmegaNode TreeN.zero) (E : R165Endo p)
    (hE : R165SelfAdjoint p E) (hi : ∀ U, E (E U)=E U) (U V : R174Vector p) :
    omegaHaarCompletion_pair p U V = omegaHaarCompletion_pair p (E U) (E V) +
      omegaHaarCompletion_pair p (omegaHaarCompletion_difference p U (E U))
        (omegaHaarCompletion_difference p V (E V)) := by
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,hE U V,r179Projected_pair p E hE hi U V,
    add_neg_cancel,neg_zero,add_zero]
  rw [add_comm (omegaHaarCompletion_pair p U (E V)),LocalStar.sub_add_cancel']

theorem r179Compression_pair (p : OmegaNode TreeN.zero) (E M : R165Endo p)
    (hE : R165SelfAdjoint p E) (U V : R174Vector p) (hU : E U=U) :
    omegaHaarCompletion_pair p U (r179Compression p E M V)=omegaHaarCompletion_pair p U (M V) := by
  unfold r179Compression
  rw [← hE U (M V),hU]

theorem r179Compression_image (p : OmegaNode TreeN.zero) (E M : R165Endo p)
    (hi : ∀ U, E (E U)=E U) (U : R174Vector p) : E (r179Compression p E M U)=r179Compression p E M U :=
  hi (M U)

theorem r179Compression_scalar_cert :
    polyCheck (vv i0 + -vv i1) ((vv i0 + -(vv i1+vv i2))+vv i2)=true := by decide +kernel

theorem r179Compression_defect (p : OmegaNode TreeN.zero) (E M : R165Endo p)
    (hE : R165SelfAdjoint p E) (hi : ∀ U, E (E U)=E U) (U V : R174Vector p) (hU : E U=U) :
    r179Defect p (r179Compression p E M) U V = r179Defect p M U V +
      omegaHaarCompletion_pair p (r179Leak p E M U) (r179Leak p E M V) := by
  unfold r179Defect
  rw [r179Compression_pair p E M hE U V hU]
  have hs := r179Projection_split_pair p E hE hi (M U) (M V)
  unfold r179Leak r179Compression
  rw [hs]
  exact polyCheck_sound (lookup [omegaHaarCompletion_pair p U (M V),
    omegaHaarCompletion_pair p (E (M U)) (E (M V)),
    omegaHaarCompletion_pair p (omegaHaarCompletion_difference p (M U) (E (M U)))
      (omegaHaarCompletion_difference p (M V) (E (M V)))]) r179Compression_scalar_cert

theorem r179Projector_defect_zero (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hP : R165SelfAdjoint p P) (hi : ∀ U, P (P U)=P U) (U V : R174Vector p) :
    r179Defect p P U V=𝟘 := by
  unfold r179Defect
  rw [r179Projected_pair p P hP hi U V,add_neg_cancel]

theorem r179Sector_compression_defect (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (E : R165Endo p)
    (hE : R165SelfAdjoint p E) (hi : ∀ U, E (E U)=E U) (U V : R174Vector p) (hU : E U=U) :
    r179Defect p (r179Compression p E (omegaHaarCompletion_reminimize p a)) U V =
      omegaHaarCompletion_pair p (r179Leak p E (omegaHaarCompletion_reminimize p a) U)
        (r179Leak p E (omegaHaarCompletion_reminimize p a) V) := by
  rw [r179Compression_defect p E _ hE hi U V hU,
    r179Projector_defect_zero p _ (omegaHaarCompletion_reminimize_selfAdjoint p a)
      (omegaHaarCompletion_reminimize_idem p a) U V,zero_add]

def r179FrameProjection (p : OmegaNode TreeN.zero) (F : R175Frame p) (U : R174Vector p) :=
  r175Embed p F (r175Coords p F U)

theorem r179FrameProjection_idem (p : OmegaNode TreeN.zero) (F : R175Frame p) (U : R174Vector p) :
    r179FrameProjection p F (r179FrameProjection p F U)=r179FrameProjection p F U := by
  unfold r179FrameProjection
  rw [r175Coords_embed]

theorem r179FrameProjection_selfAdjoint (p : OmegaNode TreeN.zero) (F : R175Frame p) :
    R165SelfAdjoint p (r179FrameProjection p F) := by
  intro U V
  unfold r179FrameProjection
  rw [r175Embed_pair_left p F _ V,omegaHaarCompletion_pair_comm p U (r175Embed p F (r175Coords p F V)),r175Embed_pair_left]
  dsimp only [r175Coords]
  rw [omegaHaarCompletion_pair_comm p F.a V,omegaHaarCompletion_pair_comm p F.b V,
    omegaHaarCompletion_pair_comm p F.c V,omegaHaarCompletion_pair_comm p F.d V,
    omegaHaarCompletion_pair_comm p F.a U,omegaHaarCompletion_pair_comm p F.b U,
    omegaHaarCompletion_pair_comm p F.c U,omegaHaarCompletion_pair_comm p F.d U]
  rw [mul_comm (omegaHaarCompletion_pair p U F.a),mul_comm (omegaHaarCompletion_pair p U F.b),
    mul_comm (omegaHaarCompletion_pair p U F.c),mul_comm (omegaHaarCompletion_pair p U F.d)]

theorem r179FrameProjection_fixed (p : OmegaNode TreeN.zero) (F : R175Frame p) (x : R175Coordinates) :
    r179FrameProjection p F (r175Embed p F x)=r175Embed p F x := by
  unfold r179FrameProjection
  rw [r175Coords_embed]

theorem r179Frame_sector_defect (p : OmegaNode TreeN.zero) (F : R175Frame p) (a : OmegaHaarAnchorIndex)
    (x y : R175Coordinates) :
    r179Defect p (r179Compression p (r179FrameProjection p F) (omegaHaarCompletion_reminimize p a))
      (r175Embed p F x) (r175Embed p F y) =
    omegaHaarCompletion_pair p (r179Leak p (r179FrameProjection p F) (omegaHaarCompletion_reminimize p a) (r175Embed p F x))
      (r179Leak p (r179FrameProjection p F) (omegaHaarCompletion_reminimize p a) (r175Embed p F y)) :=
  r179Sector_compression_defect p a _ (r179FrameProjection_selfAdjoint p F) (r179FrameProjection_idem p F) _ _ (r179FrameProjection_fixed p F x)

end Rootless
end LocalStar
