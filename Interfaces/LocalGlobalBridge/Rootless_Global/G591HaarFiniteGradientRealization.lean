import Rootless_Global.G588ShellGreenReciprocal
import Rootless_Global.G555HaarCompletionExactOrthogonality
import Rootless_Global.G0yFiniteCutSuperposition
import Rootless_Global.G508PrimitiveTraceFiniteSupport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r163FiniteGradient_completion_exists (p : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier p) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (hU : ∀ e, ¬ InL e F → omegaRealEdgeDrop U.potential e = 𝟘) :
    ∃ V : OmegaHaarNamedEnergyCompletion p, omegaHaarNamedEnergyCompletion_pinned p V = U :=
  (omegaHaarNamedEnergyCompletion_range p U).mpr
    (omegaRealFiniteGradient_truncationData p U.potential F hF hU)

def r163FiniteRationalCarrier (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    OmegaPinnedRealEnergyCarrier p :=
  omegaPinnedRationalPotential p U (omegaFiniteGradient_boundedEnergy TreeN.zero U ⟨F,hU⟩)

theorem r163FiniteRationalCarrier_drop (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (r163FiniteRationalCarrier p F U hU).potential e = TreeR.ofQ (omegaEdgeDrop TreeN.zero U e) := by
  change omegaRealEdgeDrop (fun v => TreeR.ofQ (U v) + -TreeR.ofQ (U p)) e = _
  rw [omegaRealEdgeDrop_shift,omegaRealEdgeDrop_ofQ]

theorem r163FiniteRationalCarrier_support (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e F) :
    omegaRealEdgeDrop (r163FiniteRationalCarrier p F U hU).potential e = 𝟘 := by
  rw [r163FiniteRationalCarrier_drop,hU e he,TreeR.ofQ_zero]

def r163FiniteRationalTruncation (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    OmegaPrimitiveTruncationData p (r163FiniteRationalCarrier p F U hU).potential where
  cuts := fun _ => F
  nodup := fun _ => hF
  tail := by
    intro n G _
    rw [omegaRealFiniteGradient_exterior_zero _ F (r163FiniteRationalCarrier_support p F U hU) G,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (eps_nonneg _)
  anchorName := constSeq 𝟘
  anchorValue := by
    change TreeR.ofQ (𝟘 : QStar) = _
    rw [TreeR.ofQ_zero,(r163FiniteRationalCarrier p F U hU).gauge]
  edgeNames := fun _ e => constSeq (omegaEdgeDrop TreeN.zero U e)
  edgeValues := by
    intro n e he
    change TreeR.ofQ (omegaEdgeDrop TreeN.zero U e) = _
    exact (r163FiniteRationalCarrier_drop p F U hU e).symm

def r163FiniteRationalCompletion (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarNamedEnergy_class p
    (omegaHaarTruncationNamedSequence p (r163FiniteRationalCarrier p F U hU)
      (r163FiniteRationalTruncation p F hF U hU))

theorem r163FiniteRationalCompletion_pinned (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    omegaHaarNamedEnergyCompletion_pinned p (r163FiniteRationalCompletion p F hF U hU) =
      r163FiniteRationalCarrier p F U hU :=
  omegaHaarTruncationNamedSequence_limit p _ (r163FiniteRationalTruncation p F hF U hU)

theorem r163FiniteRationalCompletion_drop (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (r163FiniteRationalCompletion p F hF U hU)).potential e =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero U e) := by
  rw [r163FiniteRationalCompletion_pinned,r163FiniteRationalCarrier_drop]

theorem r163Completion_energy_on_support (p : OmegaNode TreeN.zero) (V : OmegaHaarNamedEnergyCompletion p)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (hV : ∀ e, ¬ InL e F → omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p V).potential e = 𝟘) :
    omegaHaarCompletion_energy p V = omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p V).potential F := by
  apply TreeR.lub_unique (omegaHaarCompletion_energy_exact p V)
  constructor
  · intro M hM
    obtain ⟨G,hG,rfl⟩ := hM
    exact omegaRealEnergyOn_le_support _ F G hF hG hV
  · intro M hM
    exact hM _ ⟨F,hF,rfl⟩

theorem r163FiniteRationalCompletion_energy (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    omegaHaarCompletion_energy p (r163FiniteRationalCompletion p F hF U hU) =
      TreeR.ofQ (omegaEnergyOn TreeN.zero U F) := by
  have hS : ∀ e, ¬ InL e F → omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (r163FiniteRationalCompletion p F hF U hU)).potential e = 𝟘 := by
    intro e he
    rw [r163FiniteRationalCompletion_drop,hU e he,TreeR.ofQ_zero]
  rw [r163Completion_energy_on_support p _ F hF hS,← omegaRealEnergyOn_ofQ]
  apply omegaRealEnergyOn_eq_of_drops
  intro e
  rw [r163FiniteRationalCompletion_drop,omegaRealEdgeDrop_ofQ]

def r163CutCompletion (p : OmegaNode TreeN.zero) (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hL : NodupL (mapL Prod.fst L)) : OmegaHaarNamedEnergyCompletion p :=
  r163FiniteRationalCompletion p (mapL Prod.fst L) hL (omegaFiniteCutSum 𝟘 L) (omegaFiniteCutSum_noExterior 𝟘 L)

theorem r163CutCompletion_signedDrop (p : OmegaNode TreeN.zero) (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hL : NodupL (mapL Prod.fst L)) (e : OmegaOrientedEdge TreeN.zero) (d : QStar) (he : InL (e,d) L) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (r163CutCompletion p L hL)).potential e =
      TreeR.ofQ (-d) := by
  unfold r163CutCompletion
  rw [r163FiniteRationalCompletion_drop,omegaFiniteCutSum_drop_unique 𝟘 L hL e d he]

theorem r163CutCompletion_exterior (p : OmegaNode TreeN.zero) (L : List (OmegaOrientedEdge TreeN.zero × QStar))
    (hL : NodupL (mapL Prod.fst L)) (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (mapL Prod.fst L)) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (r163CutCompletion p L hL)).potential e = 𝟘 := by
  unfold r163CutCompletion
  rw [r163FiniteRationalCompletion_drop,omegaFiniteCutSum_noExterior 𝟘 L e he,TreeR.ofQ_zero]

end Rootless
end LocalStar
