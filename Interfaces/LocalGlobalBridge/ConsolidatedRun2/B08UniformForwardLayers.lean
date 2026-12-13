import Rootless_Global.G235FullLayerNonuniqueExtension
import Rootless_Global.G347SelectedTraceCutObstruction

open CSR CRing TField TOField

namespace LocalStar.Rootless

/-- One potential works at every forward depth of the chosen vertex. -/
theorem run2_forwardLayers_single_witness (v : OmegaNode TreeN.zero) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      OmegaExactPrimitiveEnergy TreeN.zero U 𝟙 ∧
      omegaFiniteGradient TreeN.zero U ∧
      (∀ (n : TreeN) (x : OmegaNode TreeN.zero),
        omegaFullForwardLayer v n x → U x = 𝟙) ∧
      U (omegaParent TreeN.zero v) = 𝟘 := by
  refine ⟨omegaRootConeIndicator v, omegaRootConeIndicator_exact_energy v, ?_, ?_, ?_⟩
  · exact omegaPrimitiveCutPotential_finiteGradient
      (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) 𝟘 𝟙
  · intro n x hx
    unfold omegaRootConeIndicator
    apply omegaPrimitiveCutPotential_inside
    rw [omegaStep_parent]
    exact omegaFullForwardLayer_inside_cone v x n hx
  · exact omegaPrimitiveCutPotential_trace_parent
      (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) 𝟘 𝟙

end LocalStar.Rootless

#print axioms LocalStar.Rootless.run2_forwardLayers_single_witness
