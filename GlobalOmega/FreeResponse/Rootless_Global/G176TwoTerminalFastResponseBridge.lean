import Rootless_Global.G175AnchorFreeDtNAndDualEmbedding
import Rootless_Global.G46ComputedTwoTerminalResponse
import Rootless_Global.G114IndependentFluxBilinearity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Previously constructed direct two-terminal response equals the new
    data-valued arbitrary-terminal solver on a pair. -/
theorem omegaFiniteFreeResponse_solve_pair_eq_computed
    (u v : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) :
    (omegaFiniteFreeResponse_solve_data u [u, v] (Or.inl rfl) g).1 =
      omegaComputedPairPotential u v g ∧
    (omegaFiniteFreeResponse_solve_data u [u, v] (Or.inl rfl) g).2.1 =
      omegaComputedPairEnergy u v g :=
  omegaComputedPair_unique u v g _ _
    (omegaFiniteFreeResponse_solve_data_correct u [u, v] (Or.inl rfl) g)

/-- Alternative evaluation path for two terminals: avoid the general
    split assembler by reusing the old directly computed pair solution. -/
def omegaPairFastCurrent
    (u v : OmegaNode TreeN.zero)
    (g h : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaFiniteCrossEnergy TreeN.zero
    (omegaComputedTerminalHullEdges u [u, v])
    (omegaComputedPairPotential u v g)
    (omegaComputedPairPotential u v h)

/-- Value equality is semantic; runtime complexity equality is NOT asserted. -/
theorem omegaPairFastCurrent_eq_general
    (u v : OmegaNode TreeN.zero)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaPairFastCurrent u v g h =
      omegaIndependentBoundaryCurrentValue u [u, v] (Or.inl rfl) g h := by
  unfold omegaPairFastCurrent omegaIndependentBoundaryCurrentValue
  rw [(omegaFiniteFreeResponse_solve_pair_eq_computed u v g).1,
      (omegaFiniteFreeResponse_solve_pair_eq_computed u v h).1]

/-- The direct diagonal cross current equals the already proved pair energy. -/
theorem omegaPairFastCurrent_diagonal_energy
    (u v : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaPairFastCurrent u v g g = omegaComputedPairEnergy u v g := by
  have hU := omegaComputedPair_isFreeResponse u v g
  have hB : OmegaIndependentBoundaryFlux u [u, v] g g
      (omegaPairFastCurrent u v g g) := by
    refine ⟨omegaComputedPairPotential u v g,
      omegaComputedPairEnergy u v g,
      omegaComputedPairPotential u v g, hU, hU.1, rfl⟩
  exact omegaIndependentFlux_self_energy u [u, v] (Or.inl rfl) g
    (omegaComputedPairPotential u v g)
    (omegaComputedPairEnergy u v g)
    (omegaPairFastCurrent u v g g) hU hB

/-- A direct diagonal evaluation can bypass the G172 split recursion entirely. -/
def omegaPairFastDtNDiagonal
    (u v : OmegaNode TreeN.zero) : QStar :=
  omegaComputedPairEnergy u v (omegaTerminalImpulse u)

theorem omegaPairFastDtNDiagonal_correct
    (u v : OmegaNode TreeN.zero) :
    omegaPairFastDtNDiagonal u v =
      omegaFiniteDtNMatrix u [u, v] (Or.inl rfl) u u := by
  calc
    omegaPairFastDtNDiagonal u v =
        omegaPairFastCurrent u v (omegaTerminalImpulse u)
          (omegaTerminalImpulse u) :=
      (omegaPairFastCurrent_diagonal_energy u v (omegaTerminalImpulse u)).symm
    _ = omegaFiniteDtNMatrix u [u, v] (Or.inl rfl) u u :=
      omegaPairFastCurrent_eq_general u v _ _

end Rootless
end LocalStar
