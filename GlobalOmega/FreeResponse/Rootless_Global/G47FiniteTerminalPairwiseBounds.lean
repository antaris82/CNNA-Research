import Rootless_Global.G46ComputedTwoTerminalResponse
import Rootless_Global.G36ConfluentUnconditionalEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A global energy bound with arbitrarily many prescribed terminal values
    restricts every terminal pair, with the distance *computed* from Ω. -/
theorem omegaFiniteTrace_pairwise_square_bound
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (htrace : ∀ v, InL v vs → U v = g v)
    (hbound : omegaEnergyBound TreeN.zero U M)
    (u v : OmegaNode TreeN.zero) (hu : InL u vs) (hv : InL v vs)
    (hne : u ≠ v) :
    (g u + -g v) * (g u + -g v) ≤
      natCast (omegaComputedDistance u v) * M := by
  have hh := omegaConfluentPath_square_le_distance_mul_energy
    u v (omegaComputedConfluentPath u v) U M hne hbound
  rw [htrace u hu, htrace v hv] at hh
  exact hh

/-- Restricting an already existing global free minimizer to a smaller
    terminal set cannot increase its minimum energy.  This is a strict
    statement about the primitive global variational specification. -/
theorem omegaFreeResponse_terminal_monotonicity
    (small large : List (OmegaNode TreeN.zero))
    (g U V : OmegaNode TreeN.zero → QStar) (Es El : QStar)
    (hsub : ∀ v, InL v small → InL v large)
    (hS : OmegaFiniteFreeResponse small g U Es)
    (hL : OmegaFiniteFreeResponse large g V El) : Es ≤ El := by
  exact hS.2.2 V El (fun v hv => hL.1 v (hsub v hv)) hL.2.1

/-- The already independently constructed pair minimizer is a lower
    energy bound for any finite-terminal response containing that pair. -/
theorem omegaFreeResponse_pair_energy_lower
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (u v : OmegaNode TreeN.zero) (hu : InL u vs) (hv : InL v vs) :
    omegaComputedPairEnergy u v g ≤ E := by
  have hpair := omegaComputedPair_isFreeResponse u v g
  exact hpair.2.2 U E
    (by
      intro w hw
      change w = u ∨ w = v ∨ False at hw
      cases hw with
      | inl he =>
          rw [he]
          exact hU.1 u hu
      | inr he =>
          cases he with
          | inl he =>
              rw [he]
              exact hU.1 v hv
          | inr he => exact he.elim)
    hU.2.1

/-- Global free minimum *energy* is unique for any finite terminal set,
    without asserting existence or importing the chart-based construction. -/
theorem omegaFreeResponse_energy_unique_primitive
    (vs : List (OmegaNode TreeN.zero))
    (g U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs g V M) : E = M := by
  exact TOField.le_antisymm
    (hU.2.2 V M hV.1 hV.2.1)
    (hV.2.2 U E hU.1 hU.2.1)

/-- The only possible zero-energy global finite-terminal data are
    constants on their prescribed terminal set. -/
theorem omegaFreeResponse_zero_energy_terminal_constant
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar)
    (hU : OmegaFiniteFreeResponse vs g U 𝟘)
    (u v : OmegaNode TreeN.zero) (hu : InL u vs) (hv : InL v vs) :
    g u = g v := by
  have hh := omegaEnergyBound_zero_reachable TreeN.zero U hU.2.1
    (omega_primitive_connected u v)
  calc
    g u = U u := (hU.1 u hu).symm
    _ = U v := hh
    _ = g v := hU.1 v hv

end Rootless
end LocalStar
