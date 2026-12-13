import Rootless_Global.G232FiniteEdgeIntegral
import Rootless_Global.G241FiniteEdgeIntegralGaugeTransport

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A pinned potential with finitely supported primitive gradient is precisely
    the path integral of its own edge-drop data. No completion is assumed. -/
theorem omegaPinnedFiniteGradient_reconstruct
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (ha : U a = 𝟘)
    (hsupport : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    U = omegaFiniteEdgeIntegral a F (omegaEdgeDrop TreeN.zero U) := by
  apply omegaFiniteEdgeIntegral_unique a F hF (omegaEdgeDrop TreeN.zero U)
    hsupport U ha
  intro e
  rfl

/-- The finite edge-energy equals the coordinate square sum for every
    pinned, finitely supported primitive gradient. -/
theorem omegaPinnedFiniteGradient_energy_coordinates
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (ha : U a = 𝟘)
    (hsupport : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    omegaEnergyOn TreeN.zero U F =
      sumL F (fun e => omegaEdgeDrop TreeN.zero U e *
        omegaEdgeDrop TreeN.zero U e) := by
  have heq := omegaPinnedFiniteGradient_reconstruct a F hF U ha hsupport
  exact (congrArg (fun W => omegaEnergyOn TreeN.zero W F) heq).trans
    (omegaFiniteEdgeIntegral_energy a F hF (omegaEdgeDrop TreeN.zero U))

/-- The coordinate square sum is the *exact* global primitive energy of
    the pinned finite-gradient potential, not merely an upper bound. -/
theorem omegaPinnedFiniteGradient_exactEnergy
    (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U : OmegaNode TreeN.zero → QStar)
    (ha : U a = 𝟘)
    (hsupport : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    OmegaExactPrimitiveEnergy TreeN.zero U
      (sumL F (fun e => omegaEdgeDrop TreeN.zero U e *
        omegaEdgeDrop TreeN.zero U e)) := by
  have heq := omegaPinnedFiniteGradient_reconstruct a F hF U ha hsupport
  have hE := omegaFiniteEdgeIntegral_exactEnergy a F hF (omegaEdgeDrop TreeN.zero U)
  exact Eq.mpr (congrArg (fun W => OmegaExactPrimitiveEnergy TreeN.zero W
    (sumL F (fun e => omegaEdgeDrop TreeN.zero U e *
      omegaEdgeDrop TreeN.zero U e))) heq) hE

/-- The same finite gradient has one pinned representative at every anchor,
    and both representatives carry the exact same coordinate energy. -/
theorem omegaFiniteGradient_anchor_exactEnergy
    (a b : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (c : OmegaOrientedEdge TreeN.zero → QStar) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaFiniteEdgeIntegral a F c)
      (sumL F (fun e => c e * c e)) ∧
    OmegaExactPrimitiveEnergy TreeN.zero (omegaFiniteEdgeIntegral b F c)
      (sumL F (fun e => c e * c e)) :=
  ⟨omegaFiniteEdgeIntegral_exactEnergy a F hF c,
   omegaFiniteEdgeIntegral_exactEnergy b F hF c⟩

end Rootless
end LocalStar
