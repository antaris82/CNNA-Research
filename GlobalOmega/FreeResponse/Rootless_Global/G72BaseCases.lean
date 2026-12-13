import Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaEmptyFreeResponse_energy_zero
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (h : OmegaFiniteFreeResponse [] g U E) : E = 𝟘 := by
  have hconst : OmegaFiniteFreeResponse [] g (fun _ => 𝟘) 𝟘 := by
    apply omegaPrimitiveFreeResponse_const [] g 𝟘
    intro v hv
    exact hv.elim
  exact TOField.le_antisymm
    (h.2.2 (fun _ => 𝟘) 𝟘 hconst.1 hconst.2.1)
    (omegaEnergyBound_nonneg TreeN.zero U E h.2.1)

theorem omegaEmptyFreeResponse_constant
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (h : OmegaFiniteFreeResponse [] g U E)
    (anchor : OmegaNode TreeN.zero) :
    U = (fun _ => U anchor) := by
  have hE : E = 𝟘 := omegaEmptyFreeResponse_energy_zero g U E h
  have hzero : omegaEnergyBound TreeN.zero U 𝟘 := by
    rw [← hE]
    exact h.2.1
  funext v
  exact omegaEnergyBound_zero_reachable TreeN.zero U hzero
    (omega_primitive_connected v anchor)

theorem omegaEmptyFreeResponse_iff
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (anchor : OmegaNode TreeN.zero) :
    OmegaFiniteFreeResponse [] g U E ↔
      E = 𝟘 ∧ U = (fun _ => U anchor) := by
  constructor
  · intro h
    exact ⟨omegaEmptyFreeResponse_energy_zero g U E h,
      omegaEmptyFreeResponse_constant g U E h anchor⟩
  · intro h
    obtain ⟨hE, hU⟩ := h
    rw [hU, hE]
    apply omegaPrimitiveFreeResponse_const [] g (U anchor)
    intro v hv
    exact hv.elim

theorem omegaComputedHull_fixedEdges_freeResponse
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (hfixed : ∀ e, InL e (omegaComputedTerminalHullEdges anchor vs) →
      InL e.1 vs ∧ InL (omegaStep TreeN.zero e.1 e.2) vs) :
    OmegaFiniteFreeResponse vs g
      (omegaFiniteCutTruncation anchor (omegaComputedTerminalHullEdges anchor vs) g)
      (omegaEnergyOn TreeN.zero g (omegaComputedTerminalHullEdges anchor vs)) := by
  apply omegaComputedHull_finiteMinimum_lifts anchor vs g g
  · intro v _
    rfl
  · intro V hV
    have heq : omegaEnergyOn TreeN.zero g (omegaComputedTerminalHullEdges anchor vs) =
        omegaEnergyOn TreeN.zero V (omegaComputedTerminalHullEdges anchor vs) := by
      apply omegaEnergyOn_endpoints_congr
      intro e he
      obtain ⟨hleft, hright⟩ := hfixed e he
      exact ⟨(hV e.1 hleft).symm,
        (hV (omegaStep TreeN.zero e.1 e.2) hright).symm⟩
    rw [heq]
    exact TOField.le_refl _

end Rootless
end LocalStar
