import Rootless_Global.G16SiblingFiniteCuts
import Rootless_Global.G257FiniteEnergyPointVariation
import Rootless_Global.G133OmegaMarkedStarEnergy
import Rootless_Global.G0j28ExactPrimitiveEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaCoMovingCenterEdges (v : OmegaNode TreeN.zero) (cs : List TreeN) :
    List (OmegaOrientedEdge TreeN.zero) :=
  (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
    omegaSiblingEdges v cs

def omegaCoMovingCoefficients (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (t : QStar) : List (OmegaOrientedEdge TreeN.zero × QStar) :=
  ((omegaParent TreeN.zero v, omegaIncoming TreeN.zero v), t) ::
    mapL (fun c => ((v, c), -t)) cs

def omegaCoMovingPotential (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (t : QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCutSum 𝟘 (omegaCoMovingCoefficients v cs t)

theorem omegaCoMovingCoefficients_edges (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (t : QStar) :
    mapL Prod.fst (omegaCoMovingCoefficients v cs t) =
      omegaCoMovingCenterEdges v cs := by
  have h : ∀ ds : List TreeN,
      mapL Prod.fst (mapL (fun c => ((v, c), -t)) ds) =
        omegaSiblingEdges v ds := by
    intro ds
    induction ds with
    | nil => rfl
    | cons c rest ih =>
        change (v, c) :: mapL Prod.fst (mapL (fun d => ((v, d), -t)) rest) =
          (v, c) :: omegaSiblingEdges v rest
        rw [ih]
  change (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
      mapL Prod.fst (mapL (fun c => ((v, c), -t)) cs) =
    (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
      omegaSiblingEdges v cs
  rw [h cs]

theorem omegaCoMovingCenterEdges_nodup (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) :
    NodupL (omegaCoMovingCenterEdges v cs) := by
  change NodupL ((omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
    omegaSiblingEdges v cs)
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := inL_mapL_inv h
    have hp : omegaParent TreeN.zero v = v := congrArg Prod.fst hc
    have hs : omegaStep TreeN.zero (omegaParent TreeN.zero v)
        (omegaIncoming TreeN.zero v) = v := omegaStep_parent TreeN.zero v
    rw [hp] at hs
    exact omegaStep_ne_source_of_height v (omegaIncoming TreeN.zero v) hs
  · exact omegaSiblingEdges_nodup v cs hcs

theorem omegaCoMovingCoefficients_nodup (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar) :
    NodupL (mapL Prod.fst (omegaCoMovingCoefficients v cs t)) := by
  rw [omegaCoMovingCoefficients_edges]
  exact omegaCoMovingCenterEdges_nodup v cs hcs

theorem omegaCoMovingPotential_finiteGradient (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (t : QStar) :
    omegaFiniteGradient TreeN.zero (omegaCoMovingPotential v cs t) :=
  omegaFiniteCutSum_finiteGradient 𝟘 (omegaCoMovingCoefficients v cs t)

theorem omegaCoMovingPotential_boundedEnergy (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (t : QStar) :
    omegaBoundedEnergy TreeN.zero (omegaCoMovingPotential v cs t) :=
  omegaFiniteCutSum_boundedEnergy 𝟘 (omegaCoMovingCoefficients v cs t)

theorem omegaCoMovingPotential_incoming_drop (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar) :
    omegaEdgeDrop TreeN.zero (omegaCoMovingPotential v cs t)
      (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) = -t := by
  exact omegaFiniteCutSum_drop_unique 𝟘
    (omegaCoMovingCoefficients v cs t)
    (omegaCoMovingCoefficients_nodup v cs hcs t)
    (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) t
    (Or.inl rfl)

theorem omegaCoMovingPotential_selected_drop (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar)
    (c : TreeN) (hc : InL c cs) :
    omegaEdgeDrop TreeN.zero (omegaCoMovingPotential v cs t) (v, c) = t := by
  have hm : InL ((v, c), -t) (omegaCoMovingCoefficients v cs t) :=
    Or.inr (inL_mapL (fun d => ((v, d), -t)) hc)
  have hd := omegaFiniteCutSum_drop_unique 𝟘
    (omegaCoMovingCoefficients v cs t)
    (omegaCoMovingCoefficients_nodup v cs hcs t)
    (v, c) (-t) hm
  rw [neg_neg] at hd
  exact hd

theorem omegaCoMovingPotential_outside_drop (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (t : QStar) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ InL e (omegaCoMovingCenterEdges v cs)) :
    omegaEdgeDrop TreeN.zero (omegaCoMovingPotential v cs t) e = 𝟘 := by
  apply omegaFiniteCutSum_noExterior 𝟘 (omegaCoMovingCoefficients v cs t) e
  rw [omegaCoMovingCoefficients_edges]
  exact he

theorem omegaCoMovingPotential_center_value (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (t : QStar) :
    omegaCoMovingPotential v cs t v = t := by
  have hInside : OmegaInCone TreeN.zero
      (omegaStep TreeN.zero (omegaParent TreeN.zero v)
        (omegaIncoming TreeN.zero v)) v := by
    rw [omegaStep_parent]
    exact ⟨[], rfl⟩
  have hOther : sumL (mapL (fun c => ((v, c), -t)) cs)
      (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 v) = 𝟘 := by
    apply sumL_eq_zero
    intro x hx
    obtain ⟨c, _, hc⟩ := inL_mapL_inv hx
    rw [hc]
    exact omegaPrimitiveCutPotential_outside v c 𝟘 (-t) v
      (omega_not_inCone_child_parent TreeN.zero v c)
  change (𝟘 : QStar) +
    (omegaPrimitiveCutPotential (omegaParent TreeN.zero v)
       (omegaIncoming TreeN.zero v) 𝟘 t v +
      sumL (mapL (fun c => ((v, c), -t)) cs)
        (fun x => omegaPrimitiveCutPotential x.1.1 x.1.2 𝟘 x.2 v)) = t
  rw [omegaPrimitiveCutPotential_inside
      (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v)
      𝟘 t v hInside, hOther, add_zero, zero_add]

theorem omegaCoMovingPotential_selectedChild_zero (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar)
    (c : TreeN) (hc : InL c cs) :
    omegaCoMovingPotential v cs t (omegaStep TreeN.zero v c) = 𝟘 := by
  have hd := omegaCoMovingPotential_selected_drop v cs hcs t c hc
  change omegaCoMovingPotential v cs t v +
    -omegaCoMovingPotential v cs t (omegaStep TreeN.zero v c) = t at hd
  rw [omegaCoMovingPotential_center_value] at hd
  have hneg : -omegaCoMovingPotential v cs t (omegaStep TreeN.zero v c) = 𝟘 :=
    add_left_cancel (hd.trans (add_zero t).symm)
  have h := congrArg (fun q : QStar => -q) hneg
  rw [neg_neg, neg_zero] at h
  exact h

theorem omegaCoMovingPotential_energyOn (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar) :
    omegaEnergyOn TreeN.zero (omegaCoMovingPotential v cs t)
      (omegaCoMovingCenterEdges v cs) =
      t * t + natCast (countL cs) * (t * t) := by
  unfold omegaEnergyOn omegaCoMovingCenterEdges
  change omegaEdgeCost TreeN.zero (omegaCoMovingPotential v cs t)
      (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) +
      sumL (omegaSiblingEdges v cs)
        (omegaEdgeCost TreeN.zero (omegaCoMovingPotential v cs t)) = _
  unfold omegaSiblingEdges
  rw [omegaSiblingSumMap]
  have hp : omegaEdgeCost TreeN.zero (omegaCoMovingPotential v cs t)
      (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) = t * t := by
    unfold omegaEdgeCost
    rw [omegaCoMovingPotential_incoming_drop v cs hcs t, neg_mul_neg]
  have hc : sumL cs (fun c => omegaEdgeCost TreeN.zero
      (omegaCoMovingPotential v cs t) (v, c)) =
      natCast (countL cs) * (t * t) := by
    calc
      sumL cs (fun c => omegaEdgeCost TreeN.zero
          (omegaCoMovingPotential v cs t) (v, c)) =
          sumL cs (fun _ => t * t) := by
            apply sumL_congr
            intro c hh
            unfold omegaEdgeCost
            rw [omegaCoMovingPotential_selected_drop v cs hcs t c hh]
      _ = natCast (countL cs) * (t * t) :=
        omegaFiniteSumConstant cs (t * t)
  rw [hp, hc]

theorem omegaCoMovingPotential_exactGlobalEnergy (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (t : QStar) :
    OmegaExactPrimitiveEnergy TreeN.zero (omegaCoMovingPotential v cs t)
      (t * t + natCast (countL cs) * (t * t)) := by
  refine ⟨?_, ?_⟩
  · have hb := omegaFiniteGradient_energyBound TreeN.zero
      (omegaCoMovingPotential v cs t) (omegaCoMovingCenterEdges v cs)
      (omegaCoMovingPotential_outside_drop v cs t)
    have hs : sumL (FTree.dedupL (omegaCoMovingCenterEdges v cs))
        (omegaEdgeCost TreeN.zero (omegaCoMovingPotential v cs t)) =
        t * t + natCast (countL cs) * (t * t) := by
      rw [sumL_perm (FTree.nodup_dedupL _)
        (omegaCoMovingCenterEdges_nodup v cs hcs) (FTree.mem_dedupL _) _]
      exact omegaCoMovingPotential_energyOn v cs hcs t
    rw [hs] at hb
    exact hb
  · intro M hM
    rw [← omegaCoMovingPotential_energyOn v cs hcs t]
    exact hM _ (omegaCoMovingCenterEdges_nodup v cs hcs)

end Rootless
end LocalStar
