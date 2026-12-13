import Rootless_Global.G410ConeDistanceLower

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCoMovingPotential_selectedVariation (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar) :
    OmegaFiniteSelectedVariation root cs (omegaCoMovingPotential root cs t) := by
  refine ⟨[⟨root,cs,hcs,t⟩],?_,?_⟩
  · intro m hm
    cases hm with
    | inl hm => rw [hm]; exact ⟨OmegaSelectedDescendant.origin,rfl⟩
    | inr hm => exact hm.elim
  · funext x
    change omegaCoMovingPotential root cs t x = omegaCoMovingPotential root cs t x + 𝟘
    exact (add_zero _).symm

theorem omegaRootCone_coMoving_error_energyOn (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar) :
    omegaEnergyOn TreeN.zero (fun x => omegaRootConeIndicator root x + -omegaCoMovingPotential root cs t x)
      (omegaCoMovingCenterEdges root cs) =
      (𝟙 + -t)*(𝟙 + -t) + natCast (countL cs)*(t*t) := by
  let W := fun x => omegaRootConeIndicator root x + -omegaCoMovingPotential root cs t x
  have hi : omegaEdgeDrop TreeN.zero W (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) = -(𝟙 + -t) := by
    rw [omegaEdgeDrop_sub_potentials,omegaCoMovingPotential_incoming_drop root cs hcs t]
    unfold omegaRootConeIndicator
    rw [omegaPrimitiveCutPotential_drop,zero_add,neg_neg,neg_add,neg_neg]
  have ho : ∀ c, InL c cs → omegaEdgeDrop TreeN.zero W (root,c) = -t := by
    intro c hc
    have hne : (root,c) ≠ (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) := by
      intro he
      have hn := (omegaCoMovingCenterEdges_nodup root cs hcs).1
      exact hn (he ▸ inL_mapL (fun d => (root,d)) hc)
    have hzero := omegaPrimitiveCutPotential_noExterior (omegaParent TreeN.zero root)
      (omegaIncoming TreeN.zero root) 𝟘 𝟙 (root,c) hne
    change omegaEdgeDrop TreeN.zero (omegaRootConeIndicator root) (root,c) = 𝟘 at hzero
    rw [omegaEdgeDrop_sub_potentials,hzero,omegaCoMovingPotential_selected_drop root cs hcs t c hc,zero_add]
  change omegaEdgeCost TreeN.zero W (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) +
    sumL (omegaSiblingEdges root cs) (omegaEdgeCost TreeN.zero W) = _
  unfold omegaSiblingEdges
  rw [sectorSumMap]
  have hs : sumL cs (fun c => omegaEdgeCost TreeN.zero W (root,c)) = natCast (countL cs)*(t*t) := by
    have he : sumL cs (fun c => omegaEdgeCost TreeN.zero W (root,c)) = sumL cs (fun _ => t*t) := by
      apply sumL_congr
      intro c hc
      unfold omegaEdgeCost
      rw [ho c hc,neg_mul_neg]
    rw [he,omegaFiniteSumConstant]
  rw [hs]
  change omegaEdgeDrop TreeN.zero W (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) *
    omegaEdgeDrop TreeN.zero W (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) + _ = _
  rw [hi,neg_mul_neg]

theorem omegaRootCone_coMoving_error_exactEnergy (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => omegaRootConeIndicator root x + -omegaCoMovingPotential root cs t x)
      ((𝟙 + -t)*(𝟙 + -t) + natCast (countL cs)*(t*t)) := by
  let W := fun x => omegaRootConeIndicator root x + -omegaCoMovingPotential root cs t x
  let F := omegaCoMovingCenterEdges root cs
  have hs : ∀ e, ¬ InL e F → omegaEdgeDrop TreeN.zero W e = 𝟘 := by
    intro e he
    have hn : e ≠ (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) := fun h => he (Or.inl h)
    have hz := omegaPrimitiveCutPotential_noExterior (omegaParent TreeN.zero root)
      (omegaIncoming TreeN.zero root) 𝟘 𝟙 e hn
    change omegaEdgeDrop TreeN.zero (omegaRootConeIndicator root) e = 𝟘 at hz
    rw [omegaEdgeDrop_sub_potentials,hz,omegaCoMovingPotential_outside_drop root cs t e he,
      neg_zero,add_zero]
  have hb := omegaFiniteGradient_energyBound TreeN.zero W F hs
  have he : sumL (FTree.dedupL F) (omegaEdgeCost TreeN.zero W) =
      (𝟙 + -t)*(𝟙 + -t) + natCast (countL cs)*(t*t) := by
    rw [sumL_perm (FTree.nodup_dedupL _) (omegaCoMovingCenterEdges_nodup root cs hcs) (FTree.mem_dedupL _) _]
    exact omegaRootCone_coMoving_error_energyOn root cs hcs t
  rw [he] at hb
  refine ⟨hb,?_⟩
  intro M hM
  have h := hM F (omegaCoMovingCenterEdges_nodup root cs hcs)
  change omegaEnergyOn TreeN.zero W (omegaCoMovingCenterEdges root cs) ≤ M at h
  rw [omegaRootCone_coMoving_error_energyOn root cs hcs t] at h
  exact h

end Rootless
end LocalStar
