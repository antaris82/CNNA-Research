import Rootless_Global.G208PrimitiveCutTailDensity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaUnboundedGradientSupport_not_finite
    (U : OmegaNode TreeN.zero → QStar)
    (h : ∀ F : List (OmegaOrientedEdge TreeN.zero),
      ∃ e, ¬ InL e F ∧ omegaEdgeDrop TreeN.zero U e ≠ 𝟘) :
    ¬ omegaFiniteGradient TreeN.zero U := by
  intro hfinite
  obtain ⟨F, hF⟩ := hfinite
  obtain ⟨e, he, hne⟩ := h F
  exact hne (hF e he)

theorem omegaUnboundedGradientSupport_not_freeResponse
    (anchor : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (h : ∀ F : List (OmegaOrientedEdge TreeN.zero),
      ∃ e, ¬ InL e F ∧ omegaEdgeDrop TreeN.zero U e ≠ 𝟘)
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E : QStar) :
    ¬ OmegaFiniteFreeResponse vs g U E := by
  intro hresponse
  exact omegaUnboundedGradientSupport_not_finite U h
    (omegaPrimitiveFreeResponse_finiteGradient_direct anchor vs g U E hresponse)

theorem omegaCutTailMod_freeResponse_strong_approximation
    (anchor : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (cuts : TreeN → List (OmegaOrientedEdge TreeN.zero))
    (hnodup : ∀ n, NodupL (cuts n))
    (hnested : ∀ n m, TreeN.PathLE n m → ∀ e, InL e (cuts n) → InL e (cuts m))
    (μ : TreeN → TreeN) (htail : OmegaPrimitiveCutTailMod U cuts μ)
    (k n : TreeN) (hn : TreeN.PathLE (μ k) n) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs (omegaFiniteCutTruncation anchor (cuts n) U)
        (omegaFiniteCutTruncation anchor (cuts n) U) E ∧
      omegaEnergyBound TreeN.zero
        (fun v => U v + -omegaFiniteCutTruncation anchor (cuts n) U v)
        (eps (K := QStar) k) := by
  obtain ⟨vs, E, ha, hresponse⟩ :=
    omegaPrimitiveCutTruncation_freeResponse anchor U (cuts n)
  refine ⟨vs, E, ha, hresponse, ?_⟩
  exact omegaPrimitiveCutTailMod_strongError anchor U cuts hnodup hnested μ htail k n hn

end Rootless
end LocalStar
