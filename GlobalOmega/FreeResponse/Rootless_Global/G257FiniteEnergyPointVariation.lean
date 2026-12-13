import Rootless_Global.G230CofiniteSiblingPinning
import Rootless_Global.G0xTwoEdgeEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaStep_ne_source_of_height
    (v : OmegaNode TreeN.zero) (c : TreeN) :
    omegaStep TreeN.zero v c ≠ v := by
  intro h
  exact omegaHeight_step_ne TreeN.zero v c
    (congrArg (omegaHeight TreeN.zero) h)

theorem omegaBoundedEnergy_point_supported_zero
    (v : OmegaNode TreeN.zero) (W : OmegaNode TreeN.zero → QStar)
    (M : QStar)
    (hW : omegaEnergyBound TreeN.zero W M)
    (hsupport : ∀ x, x ≠ v → W x = 𝟘) :
    W v = 𝟘 := by
  apply omegaAllChildrenEqual_forces_parent v W 𝟘 M
  · intro c
    exact hsupport _ (omegaStep_ne_source_of_height v c)
  · exact hW

theorem omegaPointSupported_energy_bound_iff_zero
    (v : OmegaNode TreeN.zero) (W : OmegaNode TreeN.zero → QStar)
    (hsupport : ∀ x, x ≠ v → W x = 𝟘) :
    (∃ M, omegaEnergyBound TreeN.zero W M) ↔ ∀ x, W x = 𝟘 := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := h
    have hv := omegaBoundedEnergy_point_supported_zero v W M hM hsupport
    intro x
    letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
    by_cases hx : x = v
    · rw [hx, hv]
    · exact hsupport x hx
  · intro hz
    refine ⟨𝟘, ?_⟩
    intro F _
    have hfun : W = (fun _ => (𝟘 : QStar)) := funext hz
    rw [hfun, omegaEnergyOn_const]
    exact TOField.le_refl 𝟘

theorem omegaCofiniteChildren_point_variation_rigidity
    (v : OmegaNode TreeN.zero) (xs : List TreeN)
    (U V : OmegaNode TreeN.zero → QStar) (c E F : QStar)
    (hchildren : ∀ k, ¬ InL k xs → U (omegaStep TreeN.zero v k) = c)
    (hagrees : ∀ x, x ≠ v → V x = U x)
    (hU : omegaEnergyBound TreeN.zero U E)
    (hV : omegaEnergyBound TreeN.zero V F) :
    V v = U v := by
  have hu := omegaCofiniteChildrenEqual_forces_parent v xs U c E hchildren hU
  have hv := omegaCofiniteChildrenEqual_forces_parent v xs V c F
    (fun k hk => (hagrees _ (omegaStep_ne_source_of_height v k)).trans (hchildren k hk)) hV
  exact hv.trans hu.symm

theorem omegaPrimitiveCut_nontrivial_bounded_variation
    (v : OmegaNode TreeN.zero) (c : TreeN) :
    ∃ W : OmegaNode TreeN.zero → QStar, ∃ M : QStar,
      omegaEnergyBound TreeN.zero W M ∧
      W v ≠ W (omegaStep TreeN.zero v c) := by
  let W := omegaPrimitiveCutPotential v c 𝟘 𝟙
  refine ⟨W, (𝟘 + -(𝟙 : QStar)) * (𝟘 + -(𝟙 : QStar)), ?_, ?_⟩
  · exact omegaPrimitiveCutPotential_energyBound v c 𝟘 𝟙
  · change omegaPrimitiveCutPotential v c 𝟘 𝟙 v ≠
      omegaPrimitiveCutPotential v c 𝟘 𝟙 (omegaStep TreeN.zero v c)
    rw [omegaPrimitiveCutPotential_trace_parent, omegaPrimitiveCutPotential_trace_child]
    exact TField.zero_ne_one

theorem omegaFiniteVertexSupport_boundedEnergy_constant
    (S : List (OmegaNode TreeN.zero))
    (U : OmegaNode TreeN.zero → QStar) (c M : QStar)
    (hM : omegaEnergyBound TreeN.zero U M)
    (hOutside : ∀ x, ¬ InL x S → U x = c) :
    ∀ v, U v = c := by
  intro v
  apply omegaCofiniteChildrenEqual_forces_parent v
    (mapL (omegaIncoming TreeN.zero) S) U c M
  · intro k hk
    apply hOutside
    intro hmem
    have hin := inL_mapL (omegaIncoming TreeN.zero) hmem
    rw [omegaIncoming_step] at hin
    exact hk hin
  · exact hM

end Rootless
end LocalStar
