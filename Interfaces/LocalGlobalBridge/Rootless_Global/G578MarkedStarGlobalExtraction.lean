import Rootless_Global.G0zPrimitiveCarrierMinimum
import Rootless_Global.G136OmegaMarkedRBridge

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

def r160MarkedTerminals (v : OmegaNode TreeN.zero) (cs : List TreeN) :
    List (OmegaNode TreeN.zero) :=
  v :: mapL (omegaStep TreeN.zero v) cs

def r160MarkedCutData (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) : List (OmegaOrientedEdge TreeN.zero × QStar) :=
  mapL (fun c => ((v, c), g (omegaStep TreeN.zero v c) + -g v)) cs

def r160MarkedExtension (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum (g v) (r160MarkedCutData v cs g)

theorem r160MarkedCutData_edges (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    mapL Prod.fst (r160MarkedCutData v cs g) = omegaMarkedStarEdges v cs := by
  unfold r160MarkedCutData omegaMarkedStarEdges
  rw [mapL_mapL]

theorem r160MarkedExtension_center (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) : r160MarkedExtension v cs g v = g v := by
  unfold r160MarkedExtension omegaFiniteCutSum
  have h : sumL (r160MarkedCutData v cs g) (fun x =>
      omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 v) = 𝟘 := by
    apply sumL_eq_zero
    intro x hx
    unfold r160MarkedCutData at hx
    obtain ⟨c, _, he⟩ := inL_mapL_inv hx
    rw [he]
    exact omegaPrimitiveCutPotential_trace_parent v c 𝟘 _
  rw [h, add_zero]

theorem r160MarkedExtension_child (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) (hF : NodupL (omegaMarkedStarEdges v cs))
    (c : TreeN) (hc : InL c cs) :
    r160MarkedExtension v cs g (omegaStep TreeN.zero v c) = g (omegaStep TreeN.zero v c) := by
  have hL : NodupL (mapL Prod.fst (r160MarkedCutData v cs g)) := by
    rw [r160MarkedCutData_edges]
    exact hF
  have hm : InL ((v,c), g (omegaStep TreeN.zero v c) + -g v) (r160MarkedCutData v cs g) :=
    inL_mapL (fun c => ((v, c), g (omegaStep TreeN.zero v c) + -g v)) hc
  have h := omegaFiniteCutSum_drop_unique (g v) (r160MarkedCutData v cs g) hL (v,c) _ hm
  change r160MarkedExtension v cs g v + -r160MarkedExtension v cs g (omegaStep TreeN.zero v c) =
    -(g (omegaStep TreeN.zero v c) + -g v) at h
  rw [r160MarkedExtension_center, neg_sub_eq] at h
  have hcanc := CRing.add_left_cancel h
  have hn := congrArg (fun x : QStar => -x) hcanc
  change -(-r160MarkedExtension v cs g (omegaStep TreeN.zero v c)) = -(-g (omegaStep TreeN.zero v c)) at hn
  rw [neg_neg, neg_neg] at hn
  exact hn

theorem r160MarkedExtension_trace (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) (hF : NodupL (omegaMarkedStarEdges v cs))
    (u : OmegaNode TreeN.zero) (hu : InL u (r160MarkedTerminals v cs)) :
    r160MarkedExtension v cs g u = g u := by
  change u = v ∨ InL u (mapL (omegaStep TreeN.zero v) cs) at hu
  cases hu with
  | inl he => rw [he, r160MarkedExtension_center]
  | inr ht =>
    obtain ⟨c, hc, he⟩ := inL_mapL_inv ht
    rw [he]
    exact r160MarkedExtension_child v cs g hF c hc

theorem r160MarkedExtension_noExterior (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (omegaMarkedStarEdges v cs)) :
    omegaEdgeDrop TreeN.zero (r160MarkedExtension v cs g) e = 𝟘 := by
  apply omegaFiniteCutSum_noExterior
  rw [r160MarkedCutData_edges]
  exact he

theorem r160MarkedPinned_energy_eq (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g U : OmegaNode TreeN.zero → QStar)
    (hU : ∀ u, InL u (r160MarkedTerminals v cs) → U u = g u) :
    omegaMarkedStarEnergy v cs U = omegaMarkedStarEnergy v cs g := by
  unfold omegaMarkedStarEnergy omegaEnergyOn
  apply sumL_congr
  intro e he
  unfold omegaMarkedStarEdges at he
  obtain ⟨c, hc, heq⟩ := inL_mapL_inv he
  rw [heq]
  change (U v + -U (omegaStep TreeN.zero v c)) * (U v + -U (omegaStep TreeN.zero v c)) =
    (g v + -g (omegaStep TreeN.zero v c)) * (g v + -g (omegaStep TreeN.zero v c))
  rw [hU v (Or.inl rfl), hU (omegaStep TreeN.zero v c) (Or.inr (inL_mapL _ hc))]

theorem r160MarkedPinned_global (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) (hF : NodupL (omegaMarkedStarEdges v cs)) :
    OmegaFiniteFreeResponse (r160MarkedTerminals v cs) g (r160MarkedExtension v cs g)
      (omegaMarkedStarEnergy v cs g) := by
  have hTrace := r160MarkedExtension_trace v cs g hF
  have hE := r160MarkedPinned_energy_eq v cs g (r160MarkedExtension v cs g) hTrace
  rw [← hE]
  apply omegaFiniteDirichletLeast_global_of_finite_support _ _ _ _ hF
  · refine ⟨hTrace, ?_⟩
    intro U hU
    change omegaMarkedStarEnergy v cs (r160MarkedExtension v cs g) ≤ omegaMarkedStarEnergy v cs U
    rw [hE, r160MarkedPinned_energy_eq v cs g U hU]
    exact TOField.le_refl _
  · exact r160MarkedExtension_noExterior v cs g

end Rootless
end LocalStar
