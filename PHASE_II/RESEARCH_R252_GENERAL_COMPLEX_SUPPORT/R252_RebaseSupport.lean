import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R247_GLOBAL_ORDER.R247_CompressionAlgebra
import RESEARCH_R251_GEOMETRIC_CLASSIFICATION.R251_SectorGeometry
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r252_rebase_pair (p t : OmegaNode TreeN.zero) (X Y : R174Vector p) :
    omegaHaarCompletion_pair t (omegaHaarCompletion_rebase p t X) (omegaHaarCompletion_rebase p t Y) =
      omegaHaarCompletion_pair p X Y := by
  unfold omegaHaarCompletion_pair
  rw [← omegaHaarCompletion_rebase_add,omegaHaarCompletion_energy_rebase,
    omegaHaarCompletion_energy_rebase,omegaHaarCompletion_energy_rebase]

theorem r252_rebase_zero (p t : OmegaNode TreeN.zero) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_zero p) = omegaHaarCompletion_zero t := by
  calc
    _ = omegaHaarCompletion_rebase p t (omegaHaarCompletion_scale p 𝟘 (omegaHaarCompletion_zero p)) :=
      congrArg (omegaHaarCompletion_rebase p t) (omegaHaarCompletion_scale_zero p _).symm
    _ = omegaHaarCompletion_scale t 𝟘 (omegaHaarCompletion_rebase p t (omegaHaarCompletion_zero p)) :=
      omegaHaarCompletion_rebase_scale p t _ _
    _ = _ := omegaHaarCompletion_scale_zero t _

theorem r252_rebase_quad (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (c0 c1 c2 : TreeR QStar) (X : R174Vector p) :
    omegaHaarCompletion_rebase p t (r247Quad p a d c0 c1 c2 X) = r247Quad t a d c0 c1 c2 (omegaHaarCompletion_rebase p t X) := by
  unfold r247Quad
  simp only [omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale,omegaHaarAngle_rebase]

theorem r252_rebase_poly (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar) (X : R174Vector p) :
    omegaHaarCompletion_rebase p t (r228AnglePoly p a d l X) = r228AnglePoly t a d l (omegaHaarCompletion_rebase p t X) := by
  unfold r228AnglePoly
  simp only [omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale,omegaHaarAngle_rebase]

theorem r252_rebase_commutator (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (X : R174Vector p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_commutator p a d X) =
      omegaHaarCompletion_commutator t a d (omegaHaarCompletion_rebase p t X) := by
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_rebase_difference]
  simp only [omegaHaarCompletion_reminimize_rebase]

def r252RebaseData {p : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData p a d) (t : OmegaNode TreeN.zero) : R252RankData t a d where
  l := D.l
  n := D.n
  r := D.r
  kappa := D.kappa
  U := omegaHaarCompletion_rebase p t D.U
  mode := by
    constructor
    · exact (omegaHaarCompletion_reminimize_rebase p t a D.U).symm.trans (congrArg (omegaHaarCompletion_rebase p t) D.mode.1)
    · exact (omegaHaarAngle_rebase p t a d D.U).symm.trans
        ((congrArg (omegaHaarCompletion_rebase p t) D.mode.2).trans (omegaHaarCompletion_rebase_scale p t D.U D.l))
  nonzero := by
    intro h
    have e := congrArg (omegaHaarCompletion_rebase t p) h
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,r252_rebase_zero] at e
    exact D.nonzero e
  norm := D.norm
  poly := by
    intro X
    have e := (r252_rebase_poly p t a d D.l (omegaHaarCompletion_rebase t p X)).symm
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,D.poly,r252_rebase_zero] at e
    exact e
  normN := D.normN
  invEnergy := by rw [r252_rebase_pair]; exact D.invEnergy
  rankOne := by
    intro X
    let Y := omegaHaarCompletion_rebase t p X
    have hX : omegaHaarCompletion_rebase p t Y = X :=
      (omegaHaarCompletion_rebase_comp t p t X).trans (omegaHaarCompletion_rebase_id t X)
    have he := congrArg (omegaHaarCompletion_rebase p t) (D.rankOne Y)
    unfold r247Emid at he ⊢
    rw [r252_rebase_quad,omegaHaarCompletion_rebase_scale,hX] at he
    have hp := r252_rebase_pair p t Y D.U
    rw [hX] at hp
    rw [hp]
    exact he

theorem r252_cross_rank_at (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (h : R251Cross a d) :
    Nonempty (R252RankData p a d) := by
  obtain ⟨o,⟨D⟩⟩ := r252_cross_rank_data a d h
  exact ⟨r252RebaseData D p⟩

end LocalStar.Rootless
