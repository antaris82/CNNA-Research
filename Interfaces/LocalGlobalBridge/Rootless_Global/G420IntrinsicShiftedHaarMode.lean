import Rootless_Global.G310SimplifiedSectorEnergy
import Rootless_Global.G45ComputedConfluentGeodesic
import Rootless_Global.G268BalancedNontrivial

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaComputedConfluent_descendant (root v : OmegaNode TreeN.zero)
    (h : OmegaInCone TreeN.zero root v) : omegaComputedConfluent v root = root := by
  have hs := omegaComputedConfluent_spec v root
  exact omegaInCone_antisymm _ _ hs.2.1 (hs.2.2 root h ⟨[],rfl⟩)

theorem omegaComputedConfluentDepth_descend (root : OmegaNode TreeN.zero) (w : Word TreeN) :
    omegaComputedConfluentDepth (omegaDescend TreeN.zero root w) root = Word.depth w := by
  apply omegaParentIter_injective TreeN.zero (omegaDescend TreeN.zero root w)
  rw [omegaComputedConfluentDepth_correct, omegaComputedConfluent_descendant root _ ⟨w,rfl⟩,
    omegaParentIter_descend]

theorem omegaUpEdges_descend_labels (root : OmegaNode TreeN.zero) (w : Word TreeN) :
    mapL Prod.snd (omegaUpEdges (omegaDescend TreeN.zero root w) (Word.depth w)) = w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change omegaIncoming TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero root w) c) ::
      mapL Prod.snd (omegaUpEdges (omegaParent TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero root w) c)) (Word.depth w)) = c :: w
    rw [omegaIncoming_step, omegaParent_step, ih]

def omegaModeRelativeWord (root v : OmegaNode TreeN.zero) : Word TreeN :=
  mapL Prod.snd (omegaUpEdges v (omegaComputedConfluentDepth v root))

theorem omegaModeRelativeWord_descend (root : OmegaNode TreeN.zero) (w : Word TreeN) :
    omegaModeRelativeWord root (omegaDescend TreeN.zero root w) = w := by
  unfold omegaModeRelativeWord
  rw [omegaComputedConfluentDepth_descend, omegaUpEdges_descend_labels]

def omegaShiftedHaarMode (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (v : OmegaNode TreeN.zero) : QStar :=
  letI : Decidable (OmegaInCone TreeN.zero root v) := omegaConeDecidable root v
  if OmegaInCone TreeN.zero root v then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (omegaModeRelativeWord root v)).2
      (A (omegaSectorFirst (omegaModeRelativeWord root v)))
  else 𝟘

theorem omegaShiftedHaarMode_descend (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar) (w : Word TreeN) :
    omegaShiftedHaarMode b root A (omegaDescend TreeN.zero root w) =
      omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2 (A (omegaSectorFirst w)) := by
  unfold omegaShiftedHaarMode
  rw [ite_eq_left (show OmegaInCone TreeN.zero root (omegaDescend TreeN.zero root w) from ⟨w,rfl⟩),
    omegaModeRelativeWord_descend]

theorem omegaShiftedHaarMode_root (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar) :
    omegaShiftedHaarMode b root A root = 𝟘 := by
  have h := omegaShiftedHaarMode_descend b root A []
  change omegaShiftedHaarMode b root A root = omegaNoteSectorProfile b TreeN.zero (A TreeN.zero) at h
  rw [omegaNoteSectorProfile_zero] at h
  exact h

theorem omegaShiftedHaarMode_exterior (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (v : OmegaNode TreeN.zero) (hv : ¬ OmegaInCone TreeN.zero root v) : omegaShiftedHaarMode b root A v = 𝟘 := by
  unfold omegaShiftedHaarMode
  rw [ite_eq_right hv]

theorem omegaShiftedHaarMode_reference (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (w : Word TreeN) :
    omegaShiftedHaarMode b root A (omegaDescend TreeN.zero root w) =
      omegaBalancedSidePotential b z label A (OmegaNode.side z label hl w) := by
  rw [omegaShiftedHaarMode_descend]
  change _ = (if z = z ∧ label = label then omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
    (A (omegaSectorFirst w)) else 𝟘)
  rw [ite_eq_left ⟨rfl,rfl⟩]

theorem omegaShiftedHaarMode_selected (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) : omegaShiftedHaarMode b root A (omegaSelectedWordNode TreeN.zero root w) =
      omegaNoteSectorProfile b (Word.depth w) (A (omegaSectorFirst (ArityEmbedding.wordOmega w))) := by
  unfold omegaSelectedWordNode
  rw [omegaShiftedHaarMode_descend, omegaSectorScan_selected]

theorem omegaShiftedHaarMode_drop_reference (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (w : Word TreeN) (k : TreeN) :
    omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) (omegaDescend TreeN.zero root w,k) =
      omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential b z label A) (OmegaNode.side z label hl w,k) := by
  change omegaShiftedHaarMode b root A (omegaDescend TreeN.zero root w) +
    -omegaShiftedHaarMode b root A (omegaDescend TreeN.zero root (k::w)) =
    omegaBalancedSidePotential b z label A (OmegaNode.side z label hl w) +
    -omegaBalancedSidePotential b z label A (OmegaNode.side z label hl (k::w))
  rw [omegaShiftedHaarMode_reference b root A z label hl w, omegaShiftedHaarMode_reference b root A z label hl (k::w)]

theorem omegaShiftedHaarMode_selected_drop (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) (omegaSelectedPrimitiveEdge TreeN.zero root w c) =
      A (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) * omegaSectorLevelDrop b (Word.depth w) 𝟙 := by
  change omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) (omegaDescend TreeN.zero root (ArityEmbedding.wordOmega w),c.idx) = _
  rw [omegaShiftedHaarMode_drop_reference b root A z label hl]
  have h := omegaBalancedSide_selected_edge_drop_exact b z label hl A w c
  unfold omegaSelectedPrimitiveEdge at h
  rw [omegaSelectedWordNode_side_form] at h
  exact h

theorem omegaShiftedHaarMode_outside_children (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (v : OmegaNode TreeN.zero) (hv : ¬ OmegaInCone TreeN.zero root v) (k : TreeN) :
    omegaShiftedHaarMode b root A (omegaStep TreeN.zero v k) = 𝟘 := by
  letI : Decidable (OmegaInCone TreeN.zero root (omegaStep TreeN.zero v k)) := omegaConeDecidable root _
  by_cases h : OmegaInCone TreeN.zero root (omegaStep TreeN.zero v k)
  · cases omega_inCone_step_back_or_root TreeN.zero root v k h with
    | inl h' => exact (hv h').elim
    | inr he => rw [he, omegaShiftedHaarMode_root]
  · exact omegaShiftedHaarMode_exterior b root A _ h

theorem omegaShiftedHaarMode_root_parent (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar) :
    omegaShiftedHaarMode b root A (omegaParent TreeN.zero root) = 𝟘 := by
  apply omegaShiftedHaarMode_exterior
  have h := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at h
  exact h

theorem omegaShiftedHaarMode_global_kirchhoff (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => A c.idx) = 𝟘) (v : OmegaNode TreeN.zero) :
    (∀ k, ¬ TreeN.PathLT k (TreeN.succ b) → omegaShiftedHaarMode b root A (omegaStep TreeN.zero v k) = omegaShiftedHaarMode b root A v) ∧
    omegaShiftedHaarMode b root A (omegaParent TreeN.zero v) + FinSum.sumC (TreeN.succ b)
      (fun c => omegaShiftedHaarMode b root A (omegaStep TreeN.zero v c.idx)) =
      (omegaNoteArity b + 𝟙) * omegaShiftedHaarMode b root A v := by
  letI : Decidable (OmegaInCone TreeN.zero root v) := omegaConeDecidable root v
  by_cases hv : OmegaInCone TreeN.zero root v
  · obtain ⟨w,rfl⟩ := hv
    have hc := omegaBalancedSide_global_kirchhoff b z label A hbal (OmegaNode.side z label hl w)
    have hchild : ∀ k, omegaShiftedHaarMode b root A (omegaStep TreeN.zero (omegaDescend TreeN.zero root w) k) =
        omegaBalancedSidePotential b z label A (omegaStep TreeN.zero (OmegaNode.side z label hl w) k) := by
      intro k
      exact omegaShiftedHaarMode_reference b root A z label hl (k::w)
    have hp : omegaShiftedHaarMode b root A (omegaParent TreeN.zero (omegaDescend TreeN.zero root w)) =
        omegaBalancedSidePotential b z label A (omegaParent TreeN.zero (OmegaNode.side z label hl w)) := by
      cases w with
      | nil => exact omegaShiftedHaarMode_root_parent b root A
      | cons k w =>
        change omegaShiftedHaarMode b root A (omegaParent TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero root w) k)) = _
        rw [omegaParent_step]
        exact omegaShiftedHaarMode_reference b root A z label hl w
    constructor
    · intro k hk
      rw [hchild, omegaShiftedHaarMode_reference b root A z label hl w]
      exact hc.1 k hk
    · rw [hp, FinSum.sumC_congr (fun c => hchild c.idx), omegaShiftedHaarMode_reference b root A z label hl w]
      exact hc.2
  · have hp : ¬ OmegaInCone TreeN.zero root (omegaParent TreeN.zero v) := fun h => hv (omegaInCone_parent_extend root v h)
    have hz := omegaShiftedHaarMode_exterior b root A v hv
    have hh := omegaShiftedHaarMode_outside_children b root A v hv
    constructor
    · intro k _
      rw [hh,hz]
    · rw [omegaShiftedHaarMode_exterior b root A _ hp, FinSum.sumC_congr (fun c => hh c.idx), FinSum.sumC_zero, hz, mul_zero, add_zero]

theorem omegaShiftedHaarMode_cut_energy (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (n : TreeN) :
    omegaEnergyOn TreeN.zero (omegaShiftedHaarMode b root A) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) =
    omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label A)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n) := by
  induction n with
  | nil => rfl
  | cons k n ih =>
    cases k
    change omegaEnergyOn TreeN.zero (omegaShiftedHaarMode b root A)
        (appL (omegaSectorLevelEdges TreeN.zero root (TreeN.succ b) n) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n)) =
      omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label A)
        (appL (omegaSectorLevelEdges TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n)
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n))
    unfold omegaEnergyOn at ih ⊢
    rw [sumL_appL, sumL_appL, ih]
    apply congrArg (fun x : QStar => x + sumL (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n)
      (omegaEdgeCost TreeN.zero (omegaBalancedSidePotential b z label A)))
    unfold omegaSectorLevelEdges
    rw [sumL_bindL, sumL_bindL]
    apply sumL_congr
    intro w _
    rw [sectorSumMap, sectorSumMap]
    apply sumL_congr
    intro c _
    unfold omegaEdgeCost
    rw [omegaShiftedHaarMode_selected_drop b root A z label hl, omegaBalancedSide_selected_edge_drop_exact]


theorem omegaShiftedHaarMode_nonzero_selected (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (v : OmegaNode TreeN.zero) (k : TreeN)
    (hne : omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) (v,k) ≠ 𝟘) :
    ∃ (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)), omegaSelectedPrimitiveEdge TreeN.zero root w c = (v,k) := by
  letI : Decidable (OmegaInCone TreeN.zero root v) := omegaConeDecidable root v
  by_cases hv : OmegaInCone TreeN.zero root v
  · obtain ⟨w,rfl⟩ := hv
    rw [omegaShiftedHaarMode_drop_reference b root A z label hl,
      omegaBalancedSide_edge_factor b z label A z label hl w k] at hne
    have hm : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label 𝟙) (OmegaNode.side z label hl w,k) ≠ 𝟘 := by
      intro h
      apply hne
      rw [h,mul_zero]
    obtain ⟨t,c,he⟩ := omegaMatchedSide_nonzero_edge_selected b z label hl 𝟙 (OmegaNode.side z label hl w) k hm
    have hp := congrArg Prod.fst he
    have hk : c.idx = k := congrArg Prod.snd he
    change omegaDescend TreeN.zero (OmegaNode.side z label hl []) (ArityEmbedding.wordOmega t) = OmegaNode.side z label hl w at hp
    have hw : ArityEmbedding.wordOmega t = w := by
      apply omegaDescend_word_injective TreeN.zero (OmegaNode.side z label hl [])
      rw [hp, omegaDescend_side, appL_nil]
    refine ⟨t,c,?_⟩
    change (omegaDescend TreeN.zero root (ArityEmbedding.wordOmega t),c.idx) = (omegaDescend TreeN.zero root w,k)
    rw [hw,hk]
  · exfalso
    apply hne
    change omegaShiftedHaarMode b root A v + -omegaShiftedHaarMode b root A (omegaStep TreeN.zero v k) = 𝟘
    rw [omegaShiftedHaarMode_exterior b root A v hv, omegaShiftedHaarMode_outside_children b root A v hv k, neg_zero, add_zero]

theorem omegaShiftedHaarMode_finite_cover (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ n, ∀ e, InL e F → omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) e ≠ 𝟘 →
      InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) := by
  letI : DecidableEq QStar := fun x y => LocalStar.decEqK x y
  induction F with
  | nil => exact ⟨TreeN.zero, fun _ h => h.elim⟩
  | cons edge F ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases he : omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) edge = 𝟘
    · refine ⟨n,?_⟩
      intro e hm hne
      cases hm with
      | inl hx => rw [hx] at hne; exact (hne he).elim
      | inr hx => exact hn e hx hne
    · obtain ⟨w,c,hw⟩ := omegaShiftedHaarMode_nonzero_selected b root A z label hl edge.1 edge.2 he
      change omegaSelectedPrimitiveEdge TreeN.zero root w c = edge at hw
      let N := TreeN.succ (Word.depth w) + n
      have hN : TreeN.PathLE n N := by
        change TreeN.PathLE n (TreeN.succ (Word.depth w) + n)
        rw [TreeN.add_comm]
        exact TreeN.le_add n _
      refine ⟨N,?_⟩
      intro e hm hne
      cases hm with
      | inl hx =>
        rw [hx,← hw]
        apply omegaSectorEdgeCut_contains
        exact TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) (TreeN.le_add _ _)
      | inr hx => exact omegaSectorEdgeCut_nested _ _ _ _ _ hN e (hn e hx hne)

theorem omegaShiftedHaarMode_finite_sample_bound (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    ∃ n, omegaEnergyOn TreeN.zero (omegaShiftedHaarMode b root A) F ≤
      omegaEnergyOn TreeN.zero (omegaShiftedHaarMode b root A) (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) := by
  letI : DecidableEq QStar := fun x y => LocalStar.decEqK x y
  obtain ⟨n,hn⟩ := omegaShiftedHaarMode_finite_cover b root A z label hl F
  refine ⟨n,?_⟩
  unfold omegaEnergyOn
  apply sectorSum_le_cover _ _ _ hF (omegaSectorEdgeCut_nodup _ _ _ _)
  · intro e
    exact mul_self_nonneg _
  · intro e he hncut
    have hz : omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) e = 𝟘 := by
      by_cases hz : omegaEdgeDrop TreeN.zero (omegaShiftedHaarMode b root A) e = 𝟘
      · exact hz
      · exact (hncut (hn e he hz)).elim
    unfold omegaEdgeCost
    rw [hz,zero_mul]

theorem omegaShiftedHaarMode_global_energy_exact (b : TreeN) (root : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (omegaShiftedHaarMode (TreeN.succ b) root A v)))
      (TreeR.ofQ (omegaBalancedAmplitudeNorm (TreeN.succ b) A * (𝟙 + -inv (omegaNoteArity (TreeN.succ b))))) := by
  have h := (omegaBalancedSideEnergySupData b z label hl A).isLUB
  rw [omegaBalancedSide_global_energy_simple] at h
  constructor
  · intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    obtain ⟨n,hn⟩ := omegaShiftedHaarMode_finite_sample_bound (TreeN.succ b) root A z label hl F hF
    rw [omegaShiftedHaarMode_cut_energy (TreeN.succ b) root A z label hl] at hn
    rw [omegaRealEnergyOn_ofQ]
    apply TreeR.le_trans (TreeR.ofQ_le_ofQ hn)
    apply h.1
    exact ⟨_,omegaSectorEdgeCut_nodup _ _ _ _,(omegaRealEnergyOn_ofQ _ _).symm⟩
  · intro y hy
    apply h.2 y
    intro x hx
    obtain ⟨F,hF,rfl⟩ := hx
    let C := omegaBalancedSideDerivedCut b z label hl A
    apply TreeR.le_of_forall_le_add_eps
    intro k
    have hb := omegaEnergyOn_le_cut_add_tail _ (C.cuts (C.modulus k)) F (C.nodup _) hF (eps k) (C.tail k)
    rw [omegaRealEnergyOn_ofQ]
    apply TreeR.le_trans (TreeR.ofQ_le_ofQ hb)
    rw [TreeR.ofQ_add]
    apply TreeR.add_le_add _ (TreeR.le_refl _)
    change TreeR.ofQ (omegaEnergyOn TreeN.zero (omegaBalancedSidePotential (TreeN.succ b) z label A)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) (C.modulus k))) ≤ y
    rw [← omegaShiftedHaarMode_cut_energy (TreeN.succ b) root A z label hl, ← omegaRealEnergyOn_ofQ]
    exact hy _ ⟨_,omegaSectorEdgeCut_nodup _ _ _ _,rfl⟩

end Rootless
end LocalStar
