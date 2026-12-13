import Phase3_0081.ReminimizeCone
import Phase3_0080.SectorBestApproximation
import RESEARCH_R242_BINARY_RETURN.R242_GaugeReturn

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "a" => (OmegaHaarAnchorIndex.mk root b)
local notation "P" => (omegaHaarCompletion_reminimize p a)
local notation "A" => (omegaSelectedChildIndices (TreeN.succ b))
local notation "O" => (omegaHaarCompletion_zero p)
local notation "C" => (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)))
local notation "L" => (p3bzRadialLimit p root b)
local notation "R" => (D C L)

theorem p3ce_moves_sector_input (ms : List OmegaCoMovingMove) (v : OmegaNode TreeN.zero) :
    r241SectorInput p a (p3cbMovesVector p ms) v =
      TreeR.ofQ (omegaFiniteCoMovingPotential ms v) + -TreeR.ofQ (omegaFiniteCoMovingPotential ms root) := by
  let F := omegaFiniteCoMovingPotential ms
  let U := r241SectorInput p a (p3cbMovesVector p ms)
  have hd : ∀ e, omegaRealEdgeDrop U e = omegaRealEdgeDrop (fun w => TreeR.ofQ (F w)) e := by
    intro e
    unfold U r241SectorInput
    rw [omegaPinnedRealRebase_edgeDrop,← r164EdgeCoord_drop,p3cb_moves_vector_coordinate,omegaRealEdgeDrop_ofQ]
  have h := omegaRealEdgeDrop_eq_constant U (fun w => TreeR.ofQ (F w)) hd root v
  have hg : U root = 𝟘 := omegaPinnedRealRebase_gauge _ root
  rw [hg,zero_add] at h
  exact h

theorem p3ce_moves_reminimize_zero (cs : List TreeN) (ms : List OmegaCoMovingMove)
    (hcs : NodupL cs) (hA : ∀ c, InL c A → InL c cs)
    (hm : ∀ m, InL m ms → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs) :
    P (p3cbMovesVector p ms) = O := by
  let F := omegaFiniteCoMovingPotential ms
  let N := omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) (mapL (fun m : OmegaCoMovingMove => m.vertex) ms)
  have h := r242_reminimize_of_offset_eventual p a (p3cbMovesVector p ms) O (-F root) N (by
    intro k w hw
    let v := omegaSelectedWordNode TreeN.zero root w
    have hv := omegaSelectedDescendant_mono_labels root A cs hA v (omegaRegularSectorNode_selected root (TreeN.succ b) w)
    have hz : F v = 𝟘 := omegaFiniteCoMoving_selectedSubtree_zero_off_centres root cs hcs ms hm v hv (by
      intro m hmem
      exact omegaRegularSectorNode_avoids_after root m.vertex _ _
        (inL_mapL (fun x : OmegaCoMovingMove => x.vertex) hmem) w
        (TreeN.le_trans (TreeN.le_add N k) hw))
    have hzero : r241SectorInput p a O v = 𝟘 := by
      unfold r241SectorInput
      rw [omegaHaarCompletion_zero_pinned,omegaPinnedRealRebase_potential]
      change (𝟘 : TreeR QStar) + -𝟘 = 𝟘
      rw [neg_zero,add_zero]
    change (r241SectorInput p a (p3cbMovesVector p ms) v + -(r241SectorInput p a O v+TreeR.ofQ (-F root))) *
      (r241SectorInput p a (p3cbMovesVector p ms) v + -(r241SectorInput p a O v+TreeR.ofQ (-F root))) ≤ _
    rw [p3ce_moves_sector_input p root b ms v,show omegaFiniteCoMovingPotential ms v = 𝟘 from hz,
      TreeR.ofQ_zero,zero_add,hzero,zero_add,TreeR.ofQ_neg,neg_neg,neg_add_cancel,zero_mul,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (eps_nonneg k))
  rw [omegaHaarCompletion_reminimize_zero] at h
  exact h

theorem p3ce_sector_reminimize_zero (cs : List TreeN) (Y : H) (hcs : NodupL cs)
    (hA : ∀ c, InL c A → InL c cs) (hY : P3ccSectorClosure p root cs Y) : P Y = O := by
  obtain ⟨ms,hm,hl⟩ := hY
  have h := r73_reminimize_strongContinuous p a _ _ hl
  apply omegaHaarCompletion_limit_unique p (fun n => P (p3cbMovesVector p (ms n))) _ _ h
  apply p3c_eventual_constant_converges p _ _ TreeN.zero
  intro n _
  exact p3ce_moves_reminimize_zero p root b cs (ms n) hcs hA (hm n)

theorem p3ce_sector_image_orthogonal (cs : List TreeN) (Y Z : H) (hcs : NodupL cs)
    (hA : ∀ c, InL c A → InL c cs) (hY : P3ccSectorClosure p root cs Y) : E Y (P Z) = 𝟘 := by
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,p3ce_sector_reminimize_zero p root b cs Y hcs hA hY,
    omegaHaarCompletion_pair_zero_left]

theorem p3ce_radial_reminimize_zero : P L = O :=
  p3ce_sector_reminimize_zero p root b A L (omegaSelectedChildIndices_nodup _) (fun _ h => h)
    (p3cc_radial_in_sector p root b)

theorem p3ce_cone_not_in_sector : ¬ P3ccSectorClosure p root A C := by
  intro hC
  obtain ⟨ms,hm,hl⟩ := hC
  have hz : E R R = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_right,p3cb_radial_residual_closed p root b C ms hm hl,
      p3cb_radial_residual_limit,neg_zero,add_zero]
  have he := (omegaHaarCompletion_pair_definite p R).mp hz
  apply p3ce_reminimize_ne_residual p root b
  rw [p3ce_reminimize_cone_zero p root b,he]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ce_moves_sector_input
#print axioms LocalStar.Rootless.p3ce_moves_reminimize_zero
#print axioms LocalStar.Rootless.p3ce_sector_reminimize_zero
#print axioms LocalStar.Rootless.p3ce_sector_image_orthogonal
#print axioms LocalStar.Rootless.p3ce_radial_reminimize_zero
#print axioms LocalStar.Rootless.p3ce_cone_not_in_sector
