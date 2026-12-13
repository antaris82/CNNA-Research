import Rootless_Global.G24TwoForwardSupportRigidity
import Rootless_Global.G26PrimitiveGradientUniqueness
import Rootless_Global.G27BalancedCenterUniqueness

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless


theorem omegaFiniteFreeResponse_twoForward_center_unique
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse
      [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g U E) :
    U (omegaStep TreeN.zero v c) =
      omegaRationalMidpoint (g v)
        (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) := by
  let w := omegaStep TreeN.zero v c
  let z := omegaStep TreeN.zero w d
  let m := omegaRationalMidpoint (g v) (g z)
  have hv : U v = g v := hU.1 v (Or.inl rfl)
  have hz : U z = g z := hU.1 z (Or.inr (Or.inl rfl))
  have hsat := omegaFiniteFreeResponse_twoForward_saturates v c d g U E hU
  have hsat' : (g v + -U w) * (g v + -U w) +
      (U w + -g z) * (U w + -g z) = E := by
    change (U v + -U w) * (U v + -U w) +
      ((U w + -U z) * (U w + -U z) + 𝟘) = E at hsat
    rw [add_zero, hv, hz] at hsat
    exact hsat
  have hE : E = (g v + -m) * (g v + -m) +
      (m + -g z) * (m + -g z) := by
    rw [omegaFiniteFreeResponse_twoForward_energy_unique v c d g U E hU]
    exact (omegaRationalMidpoint_energy (g v) (g z)).symm
  have hopt : (g v + -U w) * (g v + -U w) +
      (U w + -g z) * (U w + -g z) ≤
      (g v + -m) * (g v + -m) + (m + -g z) * (m + -g z) :=
    TOField.le_of_eq (hsat'.trans hE)
  exact omegaRationalMidpoint_unique (g v) (g z) (U w) hopt

theorem omegaFiniteFreeResponse_twoForward_unique
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse
      [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g U E) :
    U = omegaTwoForwardCutPotential v c d
      (g v)
      (omegaRationalMidpoint (g v)
        (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)))
      (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) ∧
    E = inv (𝟙 + 𝟙) *
      ((g v + -g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) *
       (g v + -g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d))) := by
  let w := omegaStep TreeN.zero v c
  let z := omegaStep TreeN.zero w d
  let m := omegaRationalMidpoint (g v) (g z)
  let C := omegaTwoForwardCutPotential v c d (g v) m (g z)
  have hv : U v = g v := hU.1 v (Or.inl rfl)
  have hz : U z = g z := hU.1 z (Or.inr (Or.inl rfl))
  have hm : U w = m :=
    omegaFiniteFreeResponse_twoForward_center_unique v c d g U E hU
  have hCv : C v = g v := omegaTwoForwardCutPotential_trace_start v c d (g v) m (g z)
  have hCw : C w = m := omegaTwoForwardCutPotential_trace_middle v c d (g v) m (g z)
  have hCz : C z = g z := omegaTwoForwardCutPotential_trace_end v c d (g v) m (g z)
  have hinside : ∀ e, InL e (omegaTwoForwardEdges v c d) →
      omegaEdgeDrop TreeN.zero U e = omegaEdgeDrop TreeN.zero C e := by
    intro e he
    change InL e [(v, c), (w, d)] at he
    cases he with
    | inl he =>
        rw [he]
        change U v + -U w = C v + -C w
        rw [hv, hm, hCv, hCw]
    | inr he =>
        cases he with
        | inl he =>
            rw [he]
            change U w + -U z = C w + -C z
            rw [hm, hz, hCw, hCz]
        | inr he => exact he.elim
  have houtC : ∀ e, ¬ InL e (omegaTwoForwardEdges v c d) →
      omegaEdgeDrop TreeN.zero C e = 𝟘 := by
    intro e he
    change ¬ InL e [(v, c), (w, d)] at he
    exact omegaFiniteCutSum_noExterior (g v)
      [((v, c), m + -g v), ((w, d), g z + -m)] e he
  constructor
  · exact omegaPotential_eq_of_finite_support_drops U C v
      (omegaTwoForwardEdges v c d) (hv.trans hCv.symm) hinside
      (omegaFiniteFreeResponse_twoForward_exterior_zero v c d g U E hU) houtC
  · exact omegaFiniteFreeResponse_twoForward_energy_unique v c d g U E hU


theorem omegaTwoForward_freeResponse_exists_unique
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      ∃ E : QStar,
        OmegaFiniteFreeResponse
          [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g U E ∧
        ∀ V M, OmegaFiniteFreeResponse
          [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g V M →
          V = U ∧ M = E := by
  let z := omegaStep TreeN.zero (omegaStep TreeN.zero v c) d
  let m := omegaRationalMidpoint (g v) (g z)
  let C := omegaTwoForwardCutPotential v c d (g v) m (g z)
  let E := inv (𝟙 + 𝟙) * ((g v + -g z) * (g v + -g z))
  refine ⟨C, E, omegaFiniteFreeResponse_twoForwardEdges_exactEnergy v c d g, ?_⟩
  intro V M hV
  exact omegaFiniteFreeResponse_twoForward_unique v c d g V M hV

end Rootless
end LocalStar
