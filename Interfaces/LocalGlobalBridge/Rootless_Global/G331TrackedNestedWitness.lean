import Rootless_Global.G328NestedDifferenceEnergy
import Rootless_Global.G314TrackedRepresentativeKernel

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Explicit coherent representatives for an infinite sequence of finite
    real edge-integrals. Stage-by-stage existential liftability alone does not
    construct this function without an additional choice principle. -/
structure OmegaNestedTrackedWitness (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) where
  representative : TreeN → OmegaTrackedEnergyQuotient a
  stageAgrees : ∀ n, omegaTrackedEnergyQuotientLimit a (representative n) =
    omegaNestedRealEdgeStage a D n

/-- The witnesses' real limit potentials inherit an explicit energy-Cauchy
    modulus from the finite quadratic-tail certificate, without choice. -/
theorem omegaNestedTrackedWitness_energyCauchy (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (C : OmegaNestedRealTailCertificate D)
    (W : OmegaNestedTrackedWitness a D) :
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaTrackedEnergyQuotientLimit a (W.representative n))
      C.modulus := by
  have heq : (fun n => omegaTrackedEnergyQuotientLimit a (W.representative n)) =
      omegaNestedRealEdgeStage a D := by
    funext n
    exact W.stageAgrees n
  rw [heq]
  exact omegaNestedRealStage_energyCauchy a D C

/-- A fixed edge has eventually the prescribed *real* gradient also on the
    actual tracked quotient representatives, not only on raw finite stages. -/
theorem omegaNestedTrackedWitness_eventual_gradient (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (W : OmegaNestedTrackedWitness a D)
    (e : OmegaOrientedEdge TreeN.zero) :
    ∃ N : TreeN, ∀ n, TreeN.PathLE N n →
      omegaRealEdgeDrop
        (omegaTrackedEnergyQuotientLimit a (W.representative n)).potential e =
          D.value e := by
  obtain ⟨N, hN⟩ := omegaNestedRealEdgeStage_eventual_gradient a D e
  refine ⟨N, ?_⟩
  intro n hn
  rw [W.stageAgrees n]
  exact hN n hn

end Rootless
end LocalStar
