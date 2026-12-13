import Rootless_Global.G240FiniteTraceCofiniteLimit

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaEnergyBound_controls_every_edge
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hM : omegaEnergyBound TreeN.zero U M)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero U e * omegaEdgeDrop TreeN.zero U e ≤ M := by
  have hsingle : NodupL [e] := ⟨(fun he => he.elim), trivial⟩
  have h := hM [e] hsingle
  rw [omegaEnergyOn_singleton] at h
  exact h

theorem omegaStarFiniteTraces_uniform_edge_drop
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (a : TreeN → QStar) (m δ : QStar)
    (hδ : 𝟘 < δ) :
    ∃ N0 : TreeN, ∀ N, TreeN.PathLE N0 N →
      ∀ e : OmegaOrientedEdge TreeN.zero,
        omegaEdgeDrop TreeN.zero
          (fun x =>
            omegaSiblingMeanPotential v (omegaStarObservedChildren cs N)
              (omegaSiblingFinitePotential v cs a m) x +
            -omegaSiblingFinitePotential v cs a m x) e *
        omegaEdgeDrop TreeN.zero
          (fun x =>
            omegaSiblingMeanPotential v (omegaStarObservedChildren cs N)
              (omegaSiblingFinitePotential v cs a m) x +
            -omegaSiblingFinitePotential v cs a m x) e ≤ δ := by
  obtain ⟨N0, hN0⟩ := omegaStarFiniteTraces_converge_to_cofinite
    v cs hcs hne a m δ hδ
  refine ⟨N0, ?_⟩
  intro N hN e
  exact omegaEnergyBound_controls_every_edge _ δ (hN0 N hN).2 e

end Rootless
end LocalStar
