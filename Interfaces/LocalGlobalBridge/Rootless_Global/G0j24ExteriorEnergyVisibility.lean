import Rootless_Global.G0j23IntrinsicSchurChain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b d : TreeN}
variable {hb : TreeN.PathLT TreeN.zero b} {hd : TreeN.PathLT TreeN.zero d}

theorem omegaFiniteFreeResponse_chart_finiteGradient
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v) :
    omegaFiniteGradient TreeN.zero U := by
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  have hE : E = omegaChartFreeEnergy C f :=
    (omegaFiniteFreeResponse_eq_chart vs hne g U E C hcover hU).2
  have hTrace : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w :=
    (omegaFiniteTerminals_trace_iff vs C hcover g U).mp hU.1
  have hBound : omegaEnergyBound TreeN.zero U (omegaChartFreeEnergy C f) := by
    rw [← hE]
    exact hU.2.1
  exact omegaChartHull_optimal_finiteGradient C f U hTrace hBound

theorem omegaFiniteFreeResponse_exterior_zero
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e
      (mapL (omegaChartOrientedEdge C) (FTree.hull C.terminals).edges)) :
    omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  have hE : E = omegaChartFreeEnergy C f :=
    (omegaFiniteFreeResponse_eq_chart vs hne g U E C hcover hU).2
  have hTrace : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w :=
    (omegaFiniteTerminals_trace_iff vs C hcover g U).mp hU.1
  have hBound : omegaEnergyBound TreeN.zero U (omegaChartFreeEnergy C f) := by
    rw [← hE]
    exact hU.2.1
  apply omegaChart_optimal_noExteriorDrop C (FTree.hull C.terminals)
    (FTree.hull_bnonempty C.terminals) f U
  · intro w _ hw
    exact hTrace w (FTree.terminal_mem_list hw)
  · exact hBound
  · exact he

theorem omegaFiniteFreeResponse_exterior_cost_zero
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e
      (mapL (omegaChartOrientedEdge C) (FTree.hull C.terminals).edges)) :
    omegaEdgeCost TreeN.zero U e = 𝟘 := by
  unfold omegaEdgeCost
  rw [omegaFiniteFreeResponse_exterior_zero vs hne g U E hU C hcover e he]
  exact zero_mul _

theorem omegaFiniteFreeResponse_global_finiteGradient
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    omegaFiniteGradient TreeN.zero U := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  exact omegaFiniteFreeResponse_chart_finiteGradient vs hne g U E hU C hcover

theorem omegaFiniteFreeResponse_exterior_gap
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hTraceV : ∀ v, InL v vs → V v = g v)
    (hBoundV : omegaEnergyBound TreeN.zero V M)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e
      (mapL (omegaChartOrientedEdge C) (FTree.hull C.terminals).edges)) :
    omegaEdgeCost TreeN.zero V e + E ≤ M := by
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  have hE : E = omegaChartFreeEnergy C f :=
    (omegaFiniteFreeResponse_eq_chart vs hne g U E C hcover hU).2
  have hTraceC : ∀ w, InL w C.terminals.list →
      V (omegaChartVertex C w) = f w :=
    (omegaFiniteTerminals_trace_iff vs C hcover g V).mp hTraceV
  have hGap :=
    omegaChartHull_exterior_energy_gap C f V M hTraceC hBoundV e he
  rw [hE]
  exact hGap

theorem omegaFiniteFreeResponse_any_arity_charts
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar)
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (hcoverC : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (hcoverD : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w D.terminals.list ∧ omegaChartVertex D w = v) :
    omegaChartFreePotential C (fun w => g (omegaChartVertex C w)) =
      omegaChartFreePotential D (fun w => g (omegaChartVertex D w)) ∧
    omegaChartFreeEnergy C (fun w => g (omegaChartVertex C w)) =
      omegaChartFreeEnergy D (fun w => g (omegaChartVertex D w)) := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists vs hne g
  have hC := omegaFiniteFreeResponse_eq_chart vs hne g U E C hcoverC hU
  have hD := omegaFiniteFreeResponse_eq_chart vs hne g U E D hcoverD hU
  exact ⟨hC.1.symm.trans hD.1, hC.2.symm.trans hD.2⟩

end Rootless
end LocalStar
