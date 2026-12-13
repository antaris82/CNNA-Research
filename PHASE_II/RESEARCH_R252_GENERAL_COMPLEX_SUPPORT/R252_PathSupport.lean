import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def r252PathData (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) : R252RankData o (r249Base o b) (r249Deep o b d (x::ρ)) where
  l := r249CL b d (x::ρ)
  n := r249CN b d (x::ρ)
  r := r240RationalNormalizer (r249Lambda b d (Word.depth (x::ρ)))
  kappa := r249CK b (x::ρ)
  U := r249Eta o b (x::ρ)
  mode := r249_eta_angleMode o b d (TreeN.le_of_lt hlt) (x::ρ)
  nonzero := r249_eta_nonzero o b x ρ
  norm := r240_rational_normalizer _ (r249C_factor_pos b d hlt x ρ)
  poly := r249C_path_poly o b d (TreeN.le_of_lt hlt) x ρ
  normN := r249C_normalizes b d hlt x ρ
  invEnergy := by rw [r249_eta_norm]; exact r249C_kappa b x ρ
  rankOne := r249C_path_rank_one o b d hlt x ρ

section
variable {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex}

theorem r252_split_plane (D : R252RankData o a d) (x y : TreeR QStar) :
    omegaHaarCompletion_reflection o a (r252Plane D x y) = r252Plane D x (-y) :=
  omegaHaarSpectralPlane_reflection o a d D.r D.l D.U D.mode x y

theorem r252_second_plane (D : R252RankData o a d) (x y : TreeR QStar) :
    omegaHaarSpectralSecondReflection o a d D.r (r252Plane D x y) = r252Plane D y x :=
  omegaHaarSpectralPlane_second o a d D.r D.l D.U D.mode D.norm x y

theorem r252_split_anticommute (D : R252RankData o a d) (x y : TreeR QStar) :
    r252J D (omegaHaarCompletion_reflection o a (r252Plane D x y)) =
      omegaHaarCompletion_neg o (omegaHaarCompletion_reflection o a (r252J D (r252Plane D x y))) := by
  rw [r252_split_plane,r252_J_plane,r252_J_plane,r252_split_plane,omegaHaarSpectralPlane_neg] <;> simp only [neg_neg]

theorem r252_J_pair_support (D : R252RankData o a d) (X Y : R174Vector o) :
    omegaHaarCompletion_pair o (r252J D X) (r252J D Y) = omegaHaarCompletion_pair o X (r252Support D Y) := by
  change omegaHaarCompletion_pair o (omegaHaarSpectralComplex o a d D.r X) (r252J D Y) = _
  rw [omegaHaarSpectralComplex_skew o a d D.r X (r252J D Y)]
  change -omegaHaarCompletion_pair o X (r252J D (r252J D Y)) = _
  rw [r252_J_square,omegaHaarCompletion_pair_neg_right,neg_neg]

theorem r252_J_kernel_P (D : R252RankData o a d) (X : R174Vector o) (hX : r252J D X = omegaHaarCompletion_zero o) :
    r252J D (r247P o a X) = omegaHaarCompletion_zero o := by
  have h := r252_offdiag_P D X
  rw [hX,show r247P o a (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero o from omegaHaarCompletion_reminimize_zero o a,
    omegaHaarCompletion_zero_add] at h
  exact h.symm

theorem r252_J_kernel_Q (D : R252RankData o a d) (X : R174Vector o) (hX : r252J D X = omegaHaarCompletion_zero o) :
    r252J D (r247P o d X) = omegaHaarCompletion_zero o := by
  have h := r252_offdiag_Q D X
  rw [hX,show r247P o d (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero o from omegaHaarCompletion_reminimize_zero o d,
    omegaHaarCompletion_zero_add] at h
  exact h.symm

theorem r252_commute_on_kernel (D : R252RankData o a d) (X : R174Vector o) (hX : r252J D X = omegaHaarCompletion_zero o) :
    r247P o a (r247P o d X) = r247P o d (r247P o a X) := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  change omegaHaarCompletion_commutator o a d X = omegaHaarCompletion_zero o
  rw [r252_C_from_J D X,hX,omegaHaarCompletion_scale_zeroVector]

end

theorem r252_cross_rank_data (a d : OmegaHaarAnchorIndex) (h : R251Cross a d) :
    ∃ o : OmegaNode TreeN.zero, Nonempty (R252RankData o a d) := by
  obtain ⟨o,b,f,x,ρ,hlt,ha,hd⟩ := h
  subst a
  subst d
  exact ⟨o,⟨r252PathData o b f hlt x ρ⟩⟩

end LocalStar.Rootless
