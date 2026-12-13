import Rootless_Global.G328NestedDifferenceEnergy
import Rootless_Global.G0j56EdgeGradientFamilyClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Every individual edge is eventually present in a nested cut, so its
    *actual real gradient* converges to the prescribed edge datum.
    No scalar choice or arbitrary coordinatewise completion is required. -/
theorem omegaNestedRealStage_gradient_converges
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (e : OmegaOrientedEdge TreeN.zero) :
    TreeR.ConvergesTo
      (fun n => omegaRealEdgeDrop (omegaNestedRealEdgeStage a D n).potential e)
      (D.value e) := by
  intro k
  obtain ⟨N, hN⟩ := omegaNestedRealEdgeStage_eventual_gradient a D e
  refine ⟨N, ?_⟩
  intro n hn
  dsimp only
  rw [hN n hn]
  exact TreeR.rclose_self (D.value e) (eps (K := QStar) k)
    (eps_nonneg (K := QStar) k)

/-- A global real pinned energy potential for *infinite* edge families with
    an explicit quadratic tail modulus.  The construction is by the existing
    path-integrated limit and not by an unlicensed countable choice. -/
def omegaNestedRealIntegratedLimit
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) : OmegaPinnedRealEnergyCarrier a :=
  omegaPinnedRealGradientLimitCarrier
    (omegaNestedRealEdgeStage a D) C.modulus
    (omegaNestedRealStage_energyCauchy a D C)
    D.value (omegaNestedRealStage_gradient_converges a D)

/-- Each primitive edge gradient is recovered *exactly*. -/
theorem omegaNestedRealIntegratedLimit_edge
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaNestedRealIntegratedLimit a D C).potential e =
      D.value e := by
  exact omegaPinnedRealGradientLimitPotential_edge
    (omegaNestedRealEdgeStage a D) D.value
    (omegaNestedRealStage_gradient_converges a D) e

/-- The finite integrations converge in *global strong energy*, not merely
    pointwise on a fixed collection of edges. -/
theorem omegaNestedRealIntegratedLimit_strong
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) :
    OmegaPinnedRealStrongConverges
      (omegaNestedRealEdgeStage a D)
      (omegaNestedRealIntegratedLimit a D C) := by
  exact omegaPinnedRealGradientLimitCarrier_strong
    (omegaNestedRealEdgeStage a D) C.modulus
    (omegaNestedRealStage_energyCauchy a D C) D.value
    (omegaNestedRealStage_gradient_converges a D)

/-- The pinned global integral is the unique pinned energy potential with
    these prescribed real primitive edge gradients. -/
theorem omegaNestedRealIntegratedLimit_unique
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D)
    (V : OmegaPinnedRealEnergyCarrier a)
    (h : ∀ e, omegaRealEdgeDrop V.potential e = D.value e) :
    V = omegaNestedRealIntegratedLimit a D C := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  exact (h e).trans (omegaNestedRealIntegratedLimit_edge a D C e).symm

/-- A second explicit cover/modulus for the same real edge family produces
    literally the same pinned potential. -/
theorem omegaNestedRealIntegratedLimit_cover_independent
    (a : OmegaNode TreeN.zero) (D D' : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D)
    (C' : OmegaNestedRealTailCertificate D')
    (h : D.value = D'.value) :
    omegaNestedRealIntegratedLimit a D C =
      omegaNestedRealIntegratedLimit a D' C' := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  rw [omegaNestedRealIntegratedLimit_edge,
    omegaNestedRealIntegratedLimit_edge]
  exact congrArg (fun f => f e) h

end Rootless
end LocalStar
