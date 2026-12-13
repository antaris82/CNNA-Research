import Rootless_Global.G272BalancedAmplitudeBounds

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Finite sum of outward primitive edge drops at the chosen sector root.
    The root lies in the global Omega tree, not a new primitive root. -/
def omegaBalancedRootCurrent (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) : QStar :=
  FinSum.sumC (TreeN.succ b) (fun c =>
    omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential b z label amplitude)
      (OmegaNode.side z label hl [], c.idx))

/-- The root flux is completely determined by the sum of the selected
    amplitudes. It is not a flux through all infinitely many Omega children. -/
theorem omegaBalancedRootCurrent_exact (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) :
    omegaBalancedRootCurrent b z label hl amplitude =
      -((𝟙 + -omegaNoteDecay b (TreeN.succ TreeN.zero)) *
        FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx)) := by
  unfold omegaBalancedRootCurrent
  have he : FinSum.sumC (TreeN.succ b) (fun c =>
      omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential b z label amplitude)
        (OmegaNode.side z label hl [], c.idx)) =
      FinSum.sumC (TreeN.succ b) (fun c =>
        -(omegaNoteSectorProfile b (TreeN.succ TreeN.zero) (amplitude c.idx))) := by
    apply FinSum.sumC_congr
    intro c
    unfold omegaEdgeDrop omegaOutFlux
    rw [omegaBalancedSidePotential_root, omegaBalancedSidePotential_first_child]
    rw [zero_add]
  rw [he, FinSum.sumC_neg]
  have hp : FinSum.sumC (TreeN.succ b) (fun c =>
      omegaNoteSectorProfile b (TreeN.succ TreeN.zero) (amplitude c.idx)) =
      (𝟙 + -omegaNoteDecay b (TreeN.succ TreeN.zero)) *
        FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) := by
    unfold omegaNoteSectorProfile
    rw [← FinSum.sumC_mul_left]
    apply FinSum.sumC_congr
    intro c
    exact (mul_comm _ _)
  rw [hp]

/-- Balanced transverse amplitudes inject no net primitive current at the
    selected root; this uses actual Omega fluxes. -/
theorem omegaBalancedRootCurrent_zero (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘) :
    omegaBalancedRootCurrent b z label hl amplitude = 𝟘 := by
  rw [omegaBalancedRootCurrent_exact, hbal, mul_zero, neg_zero]

/-- The concrete R95 dipole is a zero-net-root-current configuration.
    This does not postulate an outgoing boundary current at infinity. -/
theorem omegaSectorDipole_root_current_zero (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) :
    omegaBalancedRootCurrent (TreeN.succ b) z label hl omegaSectorDipole = 𝟘 := by
  exact omegaBalancedRootCurrent_zero (TreeN.succ b) z label hl omegaSectorDipole
    (omegaSectorDipole_balanced b)

end Rootless
end LocalStar
