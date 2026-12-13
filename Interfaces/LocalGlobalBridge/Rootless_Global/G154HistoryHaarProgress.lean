import Rootless_Global.G142OmegaHistoricalSkewChart
import Rootless_Global.G10SiblingResponse
import Rootless_Global.G112FiniteGradientFreeResponse

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

theorem omegaCutChart_eq_leaf_basis {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (hinj : ∀ i j, label i = label j → i = j) (i : Child b) :
    omegaMarkedRChart v label (omegaPrimitiveCutPotential v (label i) 𝟘 𝟙) =
      dV (LV.leaf i) := by
  funext x
  cases x with
  | center =>
      change omegaPrimitiveCutPotential v (label i) 𝟘 𝟙 v = _
      rw [omegaPrimitiveCutPotential_trace_parent, dV_leaf_center]
  | leaf j =>
      change omegaPrimitiveCutPotential v (label i) 𝟘 𝟙
        (omegaStep TreeN.zero v (label j)) = dV (LV.leaf i) (LV.leaf j)
      by_cases h : j = i
      · subst j
        rw [omegaPrimitiveCutPotential_trace_child, dV_self]
      · have hlabel : label j ≠ label i := by
          intro he
          exact h (hinj j i he)
        rw [omegaPrimitiveCutPotential_outside v (label i) 𝟘 𝟙 _
          (omegaSibling_not_inCone TreeN.zero v (label j) (label i) hlabel),
          dV_ne (by intro he; cases he; exact h rfl)]

theorem omegaHistoryChartSkew_cut_witness {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (hinj : ∀ i j, label i = label j → i = j)
    {i j : Child b} (hij : i ≠ j) :
    omegaHistoryChartSkew v label i j
      (omegaPrimitiveCutPotential v (label j) 𝟘 𝟙)
      (omegaPrimitiveCutPotential v (label i) 𝟘 𝟙) = 𝟙 := by
  unfold omegaHistoryChartSkew
  rw [omegaCutChart_eq_leaf_basis v label hinj j,
      omegaCutChart_eq_leaf_basis v label hinj i,
      skewForm_dV]
  exact histJ_orient hij

theorem omegaHistoryChartSkew_cut_witness_reverse {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (hinj : ∀ i j, label i = label j → i = j)
    {i j : Child b} (hij : i ≠ j) :
    omegaHistoryChartSkew v label j i
      (omegaPrimitiveCutPotential v (label j) 𝟘 𝟙)
      (omegaPrimitiveCutPotential v (label i) 𝟘 𝟙) = -𝟙 := by
  rw [omegaHistoryChartSkew_reverse v label hij,
    omegaHistoryChartSkew_cut_witness v label hinj hij]

theorem omegaHistoryChartSkew_cut_witness_finiteGradient {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (hinj : ∀ i j, label i = label j → i = j)
    {i j : Child b} (hij : i ≠ j) :
    omegaFiniteGradient TreeN.zero (omegaPrimitiveCutPotential v (label j) 𝟘 𝟙) ∧
    omegaFiniteGradient TreeN.zero (omegaPrimitiveCutPotential v (label i) 𝟘 𝟙) ∧
    omegaHistoryChartSkew v label i j
      (omegaPrimitiveCutPotential v (label j) 𝟘 𝟙)
      (omegaPrimitiveCutPotential v (label i) 𝟘 𝟙) = 𝟙 := by
  exact ⟨omegaPrimitiveCutPotential_finiteGradient v (label j) 𝟘 𝟙,
    omegaPrimitiveCutPotential_finiteGradient v (label i) 𝟘 𝟙,
    omegaHistoryChartSkew_cut_witness v label hinj hij⟩

theorem omegaHistoryChartSkew_globalResponses_witness {b : TreeN}
    (v : OmegaNode TreeN.zero) (label : Child b → TreeN)
    (hinj : ∀ i j, label i = label j → i = j)
    {i j : Child b} (hij : i ≠ j) :
    ∃ U W vs ws E F,
      InL v vs ∧ InL v ws ∧
      OmegaFiniteFreeResponse vs U U E ∧
      OmegaFiniteFreeResponse ws W W F ∧
      omegaHistoryChartSkew v label i j U W = 𝟙 ∧
      omegaHistoryChartSkew v label j i U W = -𝟙 := by
  let U := omegaPrimitiveCutPotential v (label j) 𝟘 𝟙
  let W := omegaPrimitiveCutPotential v (label i) 𝟘 𝟙
  obtain ⟨vs, E, hv, hU⟩ := omegaFiniteGradient_nonemptyFreeResponse v U
    (omegaPrimitiveCutPotential_finiteGradient v (label j) 𝟘 𝟙)
  obtain ⟨ws, F, hw, hW⟩ := omegaFiniteGradient_nonemptyFreeResponse v W
    (omegaPrimitiveCutPotential_finiteGradient v (label i) 𝟘 𝟙)
  exact ⟨U, W, vs, ws, E, F, hv, hw, hU, hW,
    omegaHistoryChartSkew_cut_witness v label hinj hij,
    omegaHistoryChartSkew_cut_witness_reverse v label hinj hij⟩

end Rootless
end LocalStar
