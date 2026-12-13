import Phase3_0083.SectorCutModulus
import LocalStar.FinCoercive

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (root : OmegaNode TreeN.zero) (b : TreeN)
local notation "q" => (TreeN.succ b)
local notation "A" => (omegaSelectedChildIndices b)
local notation "node" => (omegaSelectedWordNode TreeN.zero root (b := q))
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
variable (a : FinPot (TreeN.succ b))

def p3chFiniteTarget (v : OmegaNode TreeN.zero) : QStar :=
  if h : (omegaSectorScan q (omegaModeRelativeWord root v)).1 = true then
    a.fn (ArityEmbedding.liftWord q (omegaModeRelativeWord root v) ((omegaSectorScan_active_iff q _).mp h))
  else 𝟘

theorem p3ch_finite_target_word (w : Word (Child q)) : p3chFiniteTarget root b a (node w) = a.fn w := by
  have hw : omegaModeRelativeWord root (node w) = ArityEmbedding.wordOmega w :=
    omegaModeRelativeWord_descend root (ArityEmbedding.wordOmega w)
  have hs : (omegaSectorScan q (omegaModeRelativeWord root (node w))).1 = true := by
    rw [hw,omegaSectorScan_selected]
  unfold p3chFiniteTarget
  rw [dite_eq_left hs]
  apply congrArg a.fn
  apply ArityEmbedding.wordOmega_injective
  rw [ArityEmbedding.wordOmega_liftWord,hw]

def p3chFiniteMoves : List OmegaCoMovingMove :=
  omegaSelectedPointMoves A (omegaSelectedChildIndices_nodup b)
    (omegaRadialCenters root b a.dep) (p3chFiniteTarget root b a)

local notation "U" => (omegaFiniteCoMovingPotential (p3chFiniteMoves root b a))

theorem p3ch_finite_moves_valid (m : OmegaCoMovingMove) (hm : InL m (p3chFiniteMoves root b a)) :
    OmegaSelectedDescendant root A m.vertex ∧ m.children = A :=
  omegaSelectedPointMoves_valid root A (omegaSelectedChildIndices_nodup b) _ _
    (omegaRadialCenters_selected root b a.dep) m hm

theorem p3ch_finite_potential_word (w : Word (Child q)) : U (node w) = a.fn w := by
  have hz : ∀ x, OmegaSelectedDescendant root A x → ¬ InL x (omegaRadialCenters root b a.dep) → p3chFiniteTarget root b a x = 𝟘 := by
    intro x hx hn
    obtain ⟨v,hv⟩ := omegaRegularSectorNode_selected_image root b x hx
    rw [← hv,p3ch_finite_target_word]
    apply a.vanishFrom
    cases TreeN.le_or_lt (Word.depth v) a.dep with
    | inl h => exact (hn (by rw [← hv]; exact (omegaRadialCenters_mem_iff root b a.dep v).mpr h)).elim
    | inr h => exact TreeN.succ_le_of_lt h
  calc
    _ = p3chFiniteTarget root b a (node w) :=
      omegaSelectedPointMoves_match_selected root A (omegaSelectedChildIndices_nodup b)
        _ (omegaRadialCenters_nodup root b a.dep) _ (omegaRadialCenters_selected root b a.dep)
        hz _ (omegaRegularSectorNode_selected root b w)
    _ = _ := p3ch_finite_target_word root b a w

theorem p3ch_finite_incoming_drop : omegaEdgeDrop TreeN.zero U e0 = -a.fn [] := by
  have ho := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at ho
  have hz : U (omegaParent TreeN.zero root) = 𝟘 :=
    omegaSelectedPointMoves_outside_root root A (omegaSelectedChildIndices_nodup b) _ _
      (omegaRadialCenters_selected root b a.dep) _ ho
  change U (omegaParent TreeN.zero root) + -U (omegaStep TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)) = _
  rw [omegaStep_parent,hz,show U root = a.fn [] from p3ch_finite_potential_word root b a [],zero_add]

theorem p3ch_finite_selected_drop (w : Word (Child q)) (c : Child q) :
    omegaEdgeDrop TreeN.zero U (omegaSelectedPrimitiveEdge TreeN.zero root w c) = a.fn w + -a.fn (c::w) := by
  change U (node w) + -U (omegaStep TreeN.zero (node w) c.idx) = _
  rw [← omegaSelectedWordNode_cons,p3ch_finite_potential_word,p3ch_finite_potential_word]

private theorem moveCovered (m : OmegaCoMovingMove) (hm : InL m (p3chFiniteMoves root b a))
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (omegaCoMovingCenterEdges m.vertex m.children)) :
    InL e (omegaRadialCarrier root b a.dep) := by
  obtain ⟨v,hv,hmv⟩ := inL_mapL_inv hm
  let m0 : OmegaCoMovingMove := ⟨v,A,omegaSelectedChildIndices_nodup b,omegaRadialTarget root (fun _ => 𝟘) v⟩
  have hm0 : InL m0 (omegaRadialMoves root b a.dep (fun _ => 𝟘)) :=
    inL_mapL (fun x => (⟨x,A,omegaSelectedChildIndices_nodup b,omegaRadialTarget root (fun _ => 𝟘) x⟩ : OmegaCoMovingMove)) hv
  apply omegaRadialMove_edges_covered root b a.dep (fun _ => 𝟘) m0 hm0 e
  rw [hmv] at he
  exact he

theorem p3ch_finite_drop_off (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (omegaRadialCarrier root b a.dep)) :
    omegaEdgeDrop TreeN.zero U e = 𝟘 :=
  omegaFiniteCoMoving_drop_zero_outside_cover (p3chFiniteMoves root b a) (omegaRadialCarrier root b a.dep)
    (moveCovered root b a) e he

end

section
variable (root : OmegaNode TreeN.zero) (q : TreeN)

def p3chChartEdge (e : Word.Edge (Child q)) : OmegaOrientedEdge TreeN.zero :=
  omegaSelectedPrimitiveEdge TreeN.zero root e.parent e.sym

theorem p3ch_chart_edge_injective (e f : Word.Edge (Child q))
    (h : p3chChartEdge root q e = p3chChartEdge root q f) : e = f := by
  have hh := omegaSelectedPrimitiveEdge_injective TreeN.zero root e.parent f.parent e.sym f.sym h
  exact Word.Edge.ext hh.1 hh.2

theorem p3ch_chart_cut_members (n : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    InL e (mapL (p3chChartEdge root q) (Tfull q n).edges) ↔ InL e (omegaSectorEdgeCut TreeN.zero root q n) := by
  constructor
  · intro he
    obtain ⟨f,hf,heq⟩ := inL_mapL_inv he
    rw [heq]
    exact omegaSectorEdgeCut_contains TreeN.zero root q n f.parent f.sym ((Tfull_edge_iff n f).mp hf)
  · intro he
    obtain ⟨w,c,hw,heq⟩ := omegaSectorEdgeCut_member TreeN.zero root q n e he
    rw [heq]
    exact inL_mapL (p3chChartEdge root q) ((Tfull_edge_iff n (Word.edgeTo w c)).mpr hw)

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "q" => (TreeN.succ b)
variable (a : FinPot (TreeN.succ b))
local notation "E" => omegaHaarCompletion_pair p
local notation "U" => (omegaFiniteCoMovingPotential (p3chFiniteMoves root b a))

def p3chFiniteNormalVector : OmegaHaarNamedEnergyCompletion p := p3cbMovesVector p (p3chFiniteMoves root b a)

local notation "X" => (p3chFiniteNormalVector p root b a)
local notation "F" => (omegaRadialCarrier root b a.dep)

theorem p3ch_finite_vector_coordinate (e : OmegaOrientedEdge TreeN.zero) :
    r164EdgeCoord p X e = TreeR.ofQ (omegaEdgeDrop TreeN.zero U e) :=
  p3cb_moves_vector_coordinate p _ e

theorem p3ch_finite_vector_energy : E X X = TreeR.ofQ (energy0 a + a.fn [] * a.fn []) := by
  have hf : r164EdgeProjection p F X = X :=
    (r164EdgeProjection_fixed_iff p F (omegaRadialCarrier_nodup root b a.dep) X).mpr (fun e he => by
      rw [p3ch_finite_vector_coordinate,p3ch_finite_drop_off root b a e he,TreeR.ofQ_zero])
  calc
    E X X = E X (r164EdgeSum p F (r164EdgeCoord p X)) := by
      change E X X = E X (r164EdgeProjection p F X)
      rw [hf]
    _ = TreeR.ofQ (omegaEnergyOn TreeN.zero U F) := by
      rw [r164EdgeSum_pair_right]
      change SComplex.sumRL F (fun e => r164EdgeCoord p X e * r164EdgeCoord p X e) =
        TreeR.ofQ (sumL F (omegaEdgeCost TreeN.zero U))
      rw [← SComplex.sumRL_ofQ]
      apply SComplex.sumRL_congr
      intro e _
      rw [p3ch_finite_vector_coordinate,← TreeR.ofQ_mul] <;> rfl
    _ = _ := by
      unfold omegaEnergyOn
      change TreeR.ofQ (omegaEdgeCost TreeN.zero U (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) +
        sumL (omegaSectorEdgeCut TreeN.zero root q (TreeN.succ a.dep)) (omegaEdgeCost TreeN.zero U)) = _
      have hc : sumL (omegaSectorEdgeCut TreeN.zero root q (TreeN.succ a.dep)) (omegaEdgeCost TreeN.zero U) = energy0 a := by
        rw [sumL_perm (omegaSectorEdgeCut_nodup TreeN.zero root q _) (sectorNodupMap _ _
          (p3ch_chart_edge_injective root q) (Tfull q (TreeN.succ a.dep)).edges_nodup)
          (fun e => (p3ch_chart_cut_members root q _ e).symm),sectorSumMap,energy0_eq_energyT a.vanishFrom]
        unfold energyT ebilT
        apply sumL_congr
        intro e _
        unfold p3chChartEdge omegaEdgeCost dE
        have hdrop : omegaEdgeDrop TreeN.zero U (omegaSelectedPrimitiveEdge TreeN.zero root e.parent e.sym) = -(a.fn e.child + -a.fn e.parent) := by
          rw [p3ch_finite_selected_drop,e.incid,neg_add,neg_neg,add_comm (-a.fn (e.sym :: e.parent))]
        rw [hdrop,neg_mul_neg]
      rw [hc,omegaEdgeCost,p3ch_finite_incoming_drop,neg_mul_neg,add_comm (a.fn [] * a.fn [])]

def p3chWordParentValue : Word (Child q) → QStar
  | [] => 𝟘
  | _::w => a.fn w

private theorem incomingCoordinate (w : Word (Child q)) :
    r164EdgeCoord p X (omegaParent TreeN.zero (omegaSelectedWordNode TreeN.zero root w),
      omegaIncoming TreeN.zero (omegaSelectedWordNode TreeN.zero root w)) =
      TreeR.ofQ (p3chWordParentValue b a w + -a.fn w) := by
  cases w with
  | nil =>
    rw [p3ch_finite_vector_coordinate]
    change TreeR.ofQ (omegaEdgeDrop TreeN.zero U (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)) = TreeR.ofQ (𝟘 + -a.fn [])
    rw [p3ch_finite_incoming_drop,zero_add]
  | cons c w =>
    rw [omegaSelectedWordNode_cons,omegaParent_step,omegaIncoming_step,p3ch_finite_vector_coordinate]
    change TreeR.ofQ (omegaEdgeDrop TreeN.zero U (omegaSelectedPrimitiveEdge TreeN.zero root w c)) = _
    rw [p3ch_finite_selected_drop] <;> rfl

private theorem outgoingPair (w : Word (Child q)) :
    SComplex.sumRL (omegaMarkedStarEdges (omegaSelectedWordNode TreeN.zero root w) (omegaSelectedChildIndices b)) (r164EdgeCoord p X) =
    TreeR.ofQ (FinSum.sumC q (fun c => a.fn w + -a.fn (c::w))) := by
  let v := omegaSelectedWordNode TreeN.zero root w
  let Fs := omegaMarkedStarEdges v (omegaSelectedChildIndices b)
  calc
    _ = SComplex.sumRL Fs (fun e => TreeR.ofQ (omegaEdgeDrop TreeN.zero U e)) :=
      SComplex.sumRL_congr Fs (fun e _ => p3ch_finite_vector_coordinate p root b a e)
    _ = TreeR.ofQ (sumL Fs (omegaEdgeDrop TreeN.zero U)) := SComplex.sumRL_ofQ _ Fs
    _ = _ := by
      apply congrArg TreeR.ofQ
      unfold Fs omegaMarkedStarEdges omegaSelectedChildIndices
      rw [sectorSumMap,sectorSumMap,FinSum.sumC_eq_fold,← sumL_eq_sumList]
      apply sumL_congr
      intro c _
      exact p3ch_finite_selected_drop root b a w c

theorem p3ch_finite_normal_row (w : Word (Child q)) :
    E X (p3boMarkedNormal p (omegaSelectedWordNode TreeN.zero root w) (omegaSelectedChildIndices b)) =
      TreeR.ofQ (a.fn w + -p3chWordParentValue b a w + FinSum.sumC q (fun c => a.fn w + -a.fn (c::w))) := by
  rw [p3bx_marked_pair_formula,incomingCoordinate p root b a w,outgoingPair p root b a w,
    ← TreeR.ofQ_neg,LocalStar.neg_sub_eq,← TreeR.ofQ_add]


theorem p3ch_finite_normal_coercive : TreeR.ofQ (cLow q * pair0 a a) ≤ E X X := by
  rw [p3ch_finite_vector_energy]
  apply TreeR.ofQ_le_ofQ
  exact TOField.le_trans (coercive_lower (TreeN.zero_lt_succ b) a)
    (TOField.le_add_of_nonneg_right (LocalStar.mul_self_nonneg (a.fn [])))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3chFiniteTarget
#print axioms LocalStar.Rootless.p3ch_finite_target_word
#print axioms LocalStar.Rootless.p3chFiniteMoves
#print axioms LocalStar.Rootless.p3ch_finite_moves_valid
#print axioms LocalStar.Rootless.p3ch_finite_potential_word
#print axioms LocalStar.Rootless.p3ch_finite_incoming_drop
#print axioms LocalStar.Rootless.p3ch_finite_selected_drop
#print axioms LocalStar.Rootless.p3ch_finite_drop_off
#print axioms LocalStar.Rootless.p3chChartEdge
#print axioms LocalStar.Rootless.p3ch_chart_edge_injective
#print axioms LocalStar.Rootless.p3ch_chart_cut_members
#print axioms LocalStar.Rootless.p3chFiniteNormalVector
#print axioms LocalStar.Rootless.p3ch_finite_vector_coordinate
#print axioms LocalStar.Rootless.p3ch_finite_vector_energy
#print axioms LocalStar.Rootless.p3ch_finite_normal_coercive

#print axioms LocalStar.Rootless.p3chWordParentValue
#print axioms LocalStar.Rootless.p3ch_finite_normal_row
