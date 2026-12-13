import Rootless_Global.G341ForwardRayRigidity
import Rootless_Global.G342FiniteCoMovingVariations

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Finite co-moving superpositions cannot vanish along every forward
    child-step ray unless the resulting potential is identically zero. -/
theorem omegaFiniteCoMoving_fullTrace_rigidity
    (moves : List OmegaCoMovingMove)
    (h : ∀ ρ, OmegaChildStepRay ρ →
      OmegaVanishesAlong (omegaFiniteCoMovingPotential moves) ρ)
    (v : OmegaNode TreeN.zero) :
    omegaFiniteCoMovingPotential moves v = 𝟘 := by
  obtain ⟨E, hE⟩ := omegaFiniteGradient_boundedEnergy TreeN.zero
    (omegaFiniteCoMovingPotential moves) (omegaFiniteCoMoving_finiteGradient moves)
  exact omegaForwardRayRigidity (omegaFiniteCoMovingPotential moves) E hE h v

/-- A pointwise nonzero finite co-moving superposition is incompatible
    with fixing the complete vanishing forward-ray trace. -/
theorem omegaFiniteCoMoving_nonzero_changes_fullTrace
    (moves : List OmegaCoMovingMove) (v : OmegaNode TreeN.zero)
    (hv : omegaFiniteCoMovingPotential moves v ≠ 𝟘) :
    ¬ (∀ ρ, OmegaChildStepRay ρ →
      OmegaVanishesAlong (omegaFiniteCoMovingPotential moves) ρ) := by
  intro h
  exact hv (omegaFiniteCoMoving_fullTrace_rigidity moves h v)

end Rootless
end LocalStar
