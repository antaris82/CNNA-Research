import Rootless_Global.G668HaarSectorFiniteSupportObstruction
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless.RationalFiniteCutStock

local notation "N" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

def sectorLift (a : OmegaHaarAnchorIndex) (edges : List E) (U : N → QStar) : N → QStar :=
  omegaHaarFiniteLift a.b a.root (omegaHaarFiniteRationalCode a.root a.b edges (r178ShiftQ U a.root))

theorem finite_cut_exact_coordinate (p : N) (a : OmegaHaarAnchorIndex)
    (edges : List E) (hn : NodupL edges) (U : N → QStar)
    (hs : ∀ e, ¬ InL e edges → omegaEdgeDrop TreeN.zero U e = 𝟘) (e : E) :
    r164EdgeCoord p (omegaHaarCompletion_reminimize p a (r163FiniteRationalCompletion p edges hn U hs)) e =
      ofQ (omegaEdgeDrop TreeN.zero (sectorLift a edges U) e) := by
  rw [r164EdgeCoord_drop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge]
  change omegaRealEdgeDrop
    (omegaHaarStagePotential a.root a.b
      (omegaHaarCompletion_sectorStage p a (r163FiniteRationalCompletion p edges hn U hs))) e = _
  rw [r178FiniteSector_stage]
  change omegaRealEdgeDrop
    (omegaHaarStagePotential a.root a.b
      (omegaHaarFiniteNamedStage a (omegaHaarFiniteRationalCode a.root a.b edges (r178ShiftQ U a.root))
        (omegaHaarFiniteRationalCode_balanced a.root a.b edges (r178ShiftQ U a.root))).stage) e = _
  rw [r228_finite_potential,omegaRealEdgeDrop_ofQ]
  rfl

theorem finite_reflection_exact_coordinate (p : N) (a : OmegaHaarAnchorIndex)
    (edges : List E) (hn : NodupL edges) (U : N → QStar)
    (hs : ∀ e, ¬ InL e edges → omegaEdgeDrop TreeN.zero U e = 𝟘) (e : E) :
    r164EdgeCoord p (omegaHaarCompletion_reflection p a (r163FiniteRationalCompletion p edges hn U hs)) e =
      ofQ ((𝟙 + 𝟙)*omegaEdgeDrop TreeN.zero (sectorLift a edges U) e + -omegaEdgeDrop TreeN.zero U e) := by
  have hp := finite_cut_exact_coordinate p a edges hn U hs e
  have hu : r164EdgeCoord p (r163FiniteRationalCompletion p edges hn U hs) e =
      ofQ (omegaEdgeDrop TreeN.zero U e) := by
    rw [r164EdgeCoord_drop,r163FiniteRationalCompletion_drop]
  unfold r164EdgeCoord at hp hu ⊢
  rw [omegaHaarCompletion_reflection,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_scale_left,hp,hu, ofQ_add,ofQ_mul,ofQ_neg]
  rfl

theorem nonzero_finite_cut_has_no_finite_support (p : N) (a : OmegaHaarAnchorIndex)
    (edges : List E) (hn : NodupL edges) (U : N → QStar)
    (hs : ∀ e, ¬ InL e edges → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (h : omegaHaarCompletion_reminimize p a (r163FiniteRationalCompletion p edges hn U hs) ≠
      omegaHaarCompletion_zero p) (cover : List E) :
    ¬ r178FiniteSupported p cover
      (omegaHaarCompletion_reminimize p a (r163FiniteRationalCompletion p edges hn U hs)) :=
  fun hc => h (r178Sector_finite_output_zero p a cover _ hc)

theorem nonzero_finite_cut_reflection_has_no_finite_cover (p : N) (a : OmegaHaarAnchorIndex)
    (edges : List E) (hn : NodupL edges) (U : N → QStar)
    (hs : ∀ e, ¬ InL e edges → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (h : omegaHaarCompletion_reminimize p a (r163FiniteRationalCompletion p edges hn U hs) ≠
      omegaHaarCompletion_zero p) (cover : List E) :
    ¬ r178FiniteSupported p cover
      (omegaHaarCompletion_reflection p a (r163FiniteRationalCompletion p edges hn U hs)) := by
  intro hout
  let x := r163FiniteRationalCompletion p edges hn U hs
  have hin : r178FiniteSupported p (appL edges cover) x := by
    intro e he
    rw [r164EdgeCoord_drop,r163FiniteRationalCompletion_drop,
      hs e (fun hi => he (inL_appL_left cover hi)),ofQ_zero]
  have hc : r178FiniteSupported p (appL edges cover) (omegaHaarCompletion_reflection p a x) :=
    fun e he => hout e (fun hi => he (inL_appL_right edges hi))
  exact r178Sector_finite_reflection_noninvariant p a _ x hin h hc

end LocalStar.Rootless.RationalFiniteCutStock
