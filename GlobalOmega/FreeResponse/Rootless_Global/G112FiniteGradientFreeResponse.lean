import Rootless_Global.G106IndependentNestedResponse
import Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence
import Rootless_Global.G0rFiniteEnergyLists

open ListOps

namespace LocalStar
namespace Rootless

/-- Every primitive edge in the finite gradient support contributes its two
    endpoints to the boundary data, but primitive edges keep weight one. -/
def omegaGradientSupportTerminals
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    List (OmegaNode TreeN.zero) :=
  appL (mapL (fun e : OmegaOrientedEdge TreeN.zero => e.1) F)
    (mapL (fun e : OmegaOrientedEdge TreeN.zero =>
      omegaStep TreeN.zero e.1 e.2) F)

/-- Any rational Omega potential with finitely supported gradient is already
    a *global* free minimiser for the endpoints of those support edges.
    No chart, local-star minimiser or nonempty support hypothesis is used. -/
theorem omegaFiniteGradient_is_primitiveFreeResponse
    (U : OmegaNode TreeN.zero → QStar)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero U e = 𝟘) :
    OmegaFiniteFreeResponse (omegaGradientSupportTerminals F) U U
      (omegaEnergyOn TreeN.zero U (FTree.dedupL F)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v _
    rfl
  · change omegaEnergyBound TreeN.zero U
      (sumL (FTree.dedupL F) (omegaEdgeCost TreeN.zero U))
    exact omegaFiniteGradient_energyBound TreeN.zero U F hF
  · intro V M hTrace hM
    have hEdges : omegaEnergyOn TreeN.zero U (FTree.dedupL F) =
        omegaEnergyOn TreeN.zero V (FTree.dedupL F) := by
      apply omegaEnergyOn_endpoints_congr
      intro e he
      have heF : InL e F := (FTree.mem_dedupL F e).mp he
      constructor
      · exact (hTrace e.1
          (inL_appL_left
            (mapL (fun f : OmegaOrientedEdge TreeN.zero =>
              omegaStep TreeN.zero f.1 f.2) F)
            (inL_mapL (fun f : OmegaOrientedEdge TreeN.zero => f.1) heF))).symm
      · exact (hTrace (omegaStep TreeN.zero e.1 e.2)
          (inL_appL_right
            (mapL (fun f : OmegaOrientedEdge TreeN.zero => f.1) F)
            (inL_mapL (fun f : OmegaOrientedEdge TreeN.zero =>
              omegaStep TreeN.zero f.1 f.2) heF))).symm
    rw [hEdges]
    exact hM (FTree.dedupL F) (FTree.nodup_dedupL F)

/-- A finitely supported primitive gradient has a free-response presentation
    with a nonempty terminal list, by explicitly adding any reference node.
    This reference node is a boundary pin, not an ontic earth or root. -/
theorem omegaFiniteGradient_nonemptyFreeResponse
    (anchor : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (hfinite : omegaFiniteGradient TreeN.zero U) :
    ∃ vs E, InL anchor vs ∧ OmegaFiniteFreeResponse vs U U E := by
  obtain ⟨F, hF⟩ := hfinite
  let S := omegaGradientSupportTerminals F
  let E := omegaEnergyOn TreeN.zero U (FTree.dedupL F)
  have hU : OmegaFiniteFreeResponse S U U E :=
    omegaFiniteGradient_is_primitiveFreeResponse U F hF
  refine ⟨anchor :: S, E, Or.inl rfl, ?_⟩
  exact omegaIndependent_refinesTrace S (anchor :: S)
    (fun v hv => Or.inr hv) U U E hU

/-- Converse from the independently proved primitive computed-hull exterior
    rigidity (G53), not from LocalStar charts. -/
theorem omegaPrimitiveFreeResponse_finiteGradient_direct
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    omegaFiniteGradient TreeN.zero U := by
  refine ⟨omegaComputedTerminalHullEdges anchor vs, ?_⟩
  intro e he
  exact omegaFreeResponse_computedHull_exterior_zero
    anchor vs g U E hU e he

/-- Exact rational primitive result: free global finite-terminal minimisers
    (with one fixed optional reference terminal) are precisely potentials
    whose primitive edge gradients have finite support.  The anchor is
    only a witness for nonemptiness; no global root or ground is asserted. -/
theorem omegaFiniteGradient_iff_primitiveNonemptyResponse
    (anchor : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteGradient TreeN.zero U ↔
      ∃ vs E, InL anchor vs ∧ OmegaFiniteFreeResponse vs U U E := by
  constructor
  · intro h
    exact omegaFiniteGradient_nonemptyFreeResponse anchor U h
  · intro h
    obtain ⟨vs, E, _, hU⟩ := h
    exact omegaPrimitiveFreeResponse_finiteGradient_direct
      anchor vs U U E hU

end Rootless
end LocalStar
