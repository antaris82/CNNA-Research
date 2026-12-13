import Rootless_Global.G325FiniteRealEdgeSurjectivity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Nested, duplicate-free finite primitive-edge probes with an explicit cover.
    The cover is part of the input; no enumeration of all Omega edges is assumed. -/
structure OmegaNestedRealEdgeData where
  value : OmegaOrientedEdge TreeN.zero → TreeR QStar
  cut : TreeN → List (OmegaOrientedEdge TreeN.zero)
  nodup : ∀ n, NodupL (cut n)
  nested : ∀ n m, TreeN.PathLE n m →
    ∀ e, InL e (cut n) → InL e (cut m)
  covers : ∀ e, ∃ n, InL e (cut n)

/-- Every stage uses the already proved finite real gradient integral. -/
def omegaNestedRealEdgeStage (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n : TreeN) : OmegaPinnedRealEnergyCarrier a :=
  omegaFiniteRealEdgeIntegral a (D.cut n) D.value

theorem omegaNestedRealEdgeStage_on (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (D.cut n)) :
    omegaRealEdgeDrop (omegaNestedRealEdgeStage a D n).potential e = D.value e := by
  exact omegaFiniteRealEdgeIntegral_on a (D.cut n) (D.nodup n) D.value e he

theorem omegaNestedRealEdgeStage_outside (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (D.cut n)) :
    omegaRealEdgeDrop (omegaNestedRealEdgeStage a D n).potential e = 𝟘 := by
  exact omegaFiniteRealEdgeIntegral_outside a (D.cut n) D.value e he

/-- Each fixed primitive gradient stabilizes, though this says nothing yet
    about convergence of the total (infinite) energy. -/
theorem omegaNestedRealEdgeStage_eventual_gradient (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (e : OmegaOrientedEdge TreeN.zero) :
    ∃ N : TreeN, ∀ n, TreeN.PathLE N n →
      omegaRealEdgeDrop (omegaNestedRealEdgeStage a D n).potential e = D.value e := by
  obtain ⟨N, hN⟩ := D.covers e
  refine ⟨N, ?_⟩
  intro n hn
  exact omegaNestedRealEdgeStage_on a D n e (D.nested N n hn e hN)

/-- Every finite probe has a tracked rational quotient representative. -/
theorem omegaNestedRealEdgeStage_tracked (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n : TreeN) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      omegaTrackedEnergyQuotientLimit a x = omegaNestedRealEdgeStage a D n := by
  exact omegaFiniteRealEdgeIntegral_tracked a (D.cut n) D.value

/-- The finite stages have exact global energies, expressed as genuine LUBs. -/
theorem omegaNestedRealEdgeStage_energy (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (n : TreeN) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaNestedRealEdgeStage a D n).potential)
      (SComplex.sumRL (D.cut n) (fun e => D.value e * D.value e)) := by
  rw [← omegaFiniteRealEdgeIntegral_energy_exact a (D.cut n) (D.nodup n) D.value]
  exact omegaFiniteRealEdgeIntegral_energy_isLUB a (D.cut n) (D.nodup n) D.value

end Rootless
end LocalStar
