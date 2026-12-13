import Rootless_Global.G413ConeOneLayerWitness
import Rootless_Global.G420IntrinsicShiftedHaarMode
import Rootless_Global.G399LocalNullTrace
import Rootless_Global.G0j29GlobalExactEnergyGap
import LocalStar.L2Match

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Ground FTree

def omegaRadialCenters (root : OmegaNode TreeN.zero) (b H : TreeN) : List (OmegaNode TreeN.zero) :=
  mapL (omegaSelectedWordNode TreeN.zero root) (Tfull (TreeN.succ b) H).verts

theorem omegaRadialCenters_nodup (root : OmegaNode TreeN.zero) (b H : TreeN) : NodupL (omegaRadialCenters root b H) :=
  nodup_mapL_inj _ (fun _ _ h => omegaSelectedWordNode_injective _ _ _ _ h) _ (Tfull (TreeN.succ b) H).nodup

theorem omegaRadialCenters_selected (root : OmegaNode TreeN.zero) (b H : TreeN) (v : OmegaNode TreeN.zero)
    (hv : InL v (omegaRadialCenters root b H)) : OmegaSelectedDescendant root (omegaSelectedChildIndices b) v := by
  obtain ⟨w,_,h⟩ := inL_mapL_inv hv
  rw [h]
  exact omegaRegularSectorNode_selected root b w

theorem omegaRadialCenters_mem_iff (root : OmegaNode TreeN.zero) (b H : TreeN) (w : Word (Child (TreeN.succ b))) :
    InL (omegaSelectedWordNode TreeN.zero root w) (omegaRadialCenters root b H) ↔ TreeN.PathLE (Word.depth w) H := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := inL_mapL_inv h
    have hwu := omegaSelectedWordNode_injective TreeN.zero root w u he
    rw [hwu]
    exact (Tfull_mem H u).mp hu
  · intro h
    exact inL_mapL _ ((Tfull_mem H w).mpr h)

def omegaRadialTarget (root : OmegaNode TreeN.zero) (p : TreeN → QStar) (v : OmegaNode TreeN.zero) : QStar :=
  p (Word.depth (omegaModeRelativeWord root v))

def omegaRadialMoves (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar) : List OmegaCoMovingMove :=
  omegaSelectedPointMoves (omegaSelectedChildIndices b) (omegaSelectedChildIndices_nodup b) (omegaRadialCenters root b H) (omegaRadialTarget root p)

def omegaRadialVariation (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar) : OmegaNode TreeN.zero → QStar :=
  omegaFiniteCoMovingPotential (omegaRadialMoves root b H p)

theorem omegaRadialVariation_valid (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar) :
    OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) (omegaRadialVariation root b H p) :=
  ⟨omegaRadialMoves root b H p,omegaSelectedPointMoves_valid root _ _ _ _ (omegaRadialCenters_selected root b H),rfl⟩

theorem omegaRadialVariation_selected_value (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (hw : TreeN.PathLE (Word.depth w) H) :
    omegaRadialVariation root b H p (omegaSelectedWordNode TreeN.zero root w) = p (Word.depth w) := by
  unfold omegaRadialVariation omegaRadialMoves
  rw [omegaSelectedPointMoves_at root _ _ _ (omegaRadialCenters_nodup root b H) _ (omegaRadialCenters_selected root b H)
    _ (omegaRegularSectorNode_selected root b w) ((omegaRadialCenters_mem_iff root b H w).mpr hw)]
  unfold omegaRadialTarget omegaSelectedWordNode
  rw [omegaModeRelativeWord_descend]
  exact congrArg p (ArityEmbedding.depth_mapWord _ w)

theorem omegaRadialVariation_selected_off (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (hw : ¬ TreeN.PathLE (Word.depth w) H) :
    omegaRadialVariation root b H p (omegaSelectedWordNode TreeN.zero root w) = 𝟘 :=
  omegaSelectedPointMoves_off root _ _ _ _ (omegaRadialCenters_selected root b H) _
    (omegaRegularSectorNode_selected root b w) (fun h => hw ((omegaRadialCenters_mem_iff root b H w).mp h))

def omegaRadialCarrier (root : OmegaNode TreeN.zero) (b H : TreeN) : List (OmegaOrientedEdge TreeN.zero) :=
  (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) :: omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) (TreeN.succ H)

theorem omegaRadialCarrier_nodup (root : OmegaNode TreeN.zero) (b H : TreeN) : NodupL (omegaRadialCarrier root b H) :=
  ⟨omegaSectorCut_incoming_not_mem root b _,omegaSectorEdgeCut_nodup _ _ _ _⟩

theorem omegaRadialMove_edges_covered (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar)
    (m : OmegaCoMovingMove) (hm : InL m (omegaRadialMoves root b H p))
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (omegaCoMovingCenterEdges m.vertex m.children)) :
    InL e (omegaRadialCarrier root b H) := by
  obtain ⟨v,hv,hmv⟩ := inL_mapL_inv hm
  rw [hmv] at he
  obtain ⟨w,hw,hvw⟩ := inL_mapL_inv hv
  have hdepth := (Tfull_mem H w).mp hw
  rw [hvw] at he
  change InL e ((omegaParent TreeN.zero (omegaSelectedWordNode TreeN.zero root w),
    omegaIncoming TreeN.zero (omegaSelectedWordNode TreeN.zero root w)) ::
    omegaSiblingEdges (omegaSelectedWordNode TreeN.zero root w) (omegaSelectedChildIndices b)) at he
  cases he with
  | inl he =>
    subst he
    cases w with
    | nil => exact Or.inl rfl
    | cons c w =>
      rw [omegaSelectedWordNode_cons,omegaParent_step,omegaIncoming_step]
      apply Or.inr
      apply omegaSectorEdgeCut_contains TreeN.zero root (TreeN.succ b) (TreeN.succ H) w c
      exact TreeN.lt_succ_of_le (TreeN.le_of_lt (TreeN.lt_of_succ_le hdepth))
  | inr he =>
    obtain ⟨k,hk,hek⟩ := inL_mapL_inv he
    obtain ⟨c,_,hkc⟩ := inL_mapL_inv hk
    rw [hek,hkc]
    exact Or.inr (omegaSectorEdgeCut_contains TreeN.zero root (TreeN.succ b) (TreeN.succ H) w c (TreeN.lt_succ_of_le hdepth))

theorem omegaRadialVariation_drop_off_carrier (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (omegaRadialCarrier root b H)) :
    omegaEdgeDrop TreeN.zero (omegaRadialVariation root b H p) e = 𝟘 :=
  omegaFiniteCoMoving_drop_zero_outside_cover (omegaRadialMoves root b H p) (omegaRadialCarrier root b H)
    (omegaRadialMove_edges_covered root b H p) e he

theorem omegaRadialConeError_exact_carrier (root : OmegaNode TreeN.zero) (b H : TreeN) (p : TreeN → QStar) :
    OmegaExactPrimitiveEnergy TreeN.zero (fun x => omegaRootConeIndicator root x + -omegaRadialVariation root b H p x)
      (omegaEnergyOn TreeN.zero (fun x => omegaRootConeIndicator root x + -omegaRadialVariation root b H p x) (omegaRadialCarrier root b H)) := by
  apply omegaExactPrimitiveEnergy_of_carrier _ _ _ (omegaRadialCarrier_nodup root b H)
  intro e he
  have hn : e ≠ (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) := fun h => he (Or.inl h)
  have hz := omegaPrimitiveCutPotential_noExterior (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟘 𝟙 e hn
  change omegaEdgeDrop TreeN.zero (omegaRootConeIndicator root) e = 𝟘 at hz
  rw [omegaEdgeDrop_sub_potentials,hz,omegaRadialVariation_drop_off_carrier root b H p e he,neg_zero,add_zero]

end Rootless
end LocalStar
