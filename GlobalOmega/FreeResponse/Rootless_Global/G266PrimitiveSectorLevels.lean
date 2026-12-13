import Rootless_Global.G264SectorShellAccounting

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem sectorNodupMap {α β : Type} (f : α → β) (xs : List α)
    (hinj : ∀ a b, f a = f b → a = b) (h : NodupL xs) : NodupL (mapL f xs) := by
  induction xs with
  | nil => exact trivial
  | cons x xs ih =>
      refine ⟨?_, ih h.2⟩
      intro hm
      obtain ⟨a, ha, he⟩ := inL_mapL_inv hm
      exact h.1 (by rw [hinj x a he]; exact ha)

theorem sectorSumMap {α β : Type} (f : α → β) (xs : List α) (g : β → QStar) :
    sumL (mapL f xs) g = sumL xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change g (f x) + sumL (mapL f xs) g = g (f x) + sumL xs (fun x => g (f x))
      rw [ih]

def omegaSectorWords (b : TreeN) : TreeN → List (Word (Child b))
  | [] => [[]]
  | _ :: n => bindL (fun c => mapL (fun w => c :: w) (omegaSectorWords b n)) (Child.enum b)

theorem omegaSectorWords_depth (b n : TreeN) (w : Word (Child b))
    (hw : InL w (omegaSectorWords b n)) : Word.depth w = n := by
  induction n generalizing w with
  | nil =>
      cases hw with
      | inl he => cases he; rfl
      | inr hf => exact hf.elim
  | cons c n ih =>
      obtain ⟨d, _, hm⟩ := (inL_bindL_iff _ _ _).mp hw
      obtain ⟨t, ht, he⟩ := inL_mapL_inv hm
      rw [he]
      change TreeN.succ (Word.depth t) = TreeN.succ n
      rw [ih t ht]

theorem omegaSectorWords_complete (b : TreeN) (w : Word (Child b)) :
    InL w (omegaSectorWords b (Word.depth w)) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons c w ih =>
      apply (inL_bindL_iff _ _ _).mpr
      exact ⟨c, Child.mem_enum b c, inL_mapL (fun t => c :: t) ih⟩

theorem omegaSectorWords_nodup (b n : TreeN) : NodupL (omegaSectorWords b n) := by
  induction n with
  | nil => exact ⟨fun h => h, trivial⟩
  | cons c n ih =>
      apply nodup_bindL _ (Child.nodup_enum b)
      · intro d
        apply sectorNodupMap _ _ _ ih
        intro x y h
        exact List.cons.inj h |>.2
      · intro d e w hd he
        obtain ⟨x, _, hx⟩ := inL_mapL_inv hd
        obtain ⟨y, _, hy⟩ := inL_mapL_inv he
        have hh : d :: x = e :: y := hx.symm.trans hy
        exact (List.cons.inj hh).1

theorem omegaSectorWords_sum (b n : TreeN) (f : Word (Child b) → QStar) :
    sumL (omegaSectorWords b n) f = omegaWordLevelSum b n f := by
  induction n generalizing f with
  | nil =>
      change f [] + 𝟘 = f []
      rw [add_zero]
  | cons c n ih =>
      cases c
      change sumL (bindL (fun d => mapL (fun w => d :: w) (omegaSectorWords b n))
          (Child.enum b)) f =
        FinSum.sumC b (fun d => omegaWordLevelSum b n (fun w => f (d :: w)))
      rw [sumL_bindL, FinSum.sumC_eq_fold, ← sumL_eq_sumList]
      apply sumL_congr
      intro d _
      rw [sectorSumMap, ih]

def omegaSectorLevelEdges (axis : TreeN) (root : OmegaNode axis) (b n : TreeN) :
    List (OmegaOrientedEdge axis) :=
  bindL (fun w => mapL (omegaSelectedPrimitiveEdge axis root w) (Child.enum b))
    (omegaSectorWords b n)

theorem omegaSectorLevelEdges_nodup (axis : TreeN) (root : OmegaNode axis) (b n : TreeN) :
    NodupL (omegaSectorLevelEdges axis root b n) := by
  unfold omegaSectorLevelEdges
  apply nodup_bindL _ (omegaSectorWords_nodup b n)
  · intro w
    apply sectorNodupMap _ _ _ (Child.nodup_enum b)
    intro c d h
    exact (omegaSelectedPrimitiveEdge_injective axis root w w c d h).2
  · intro w t e hw ht
    obtain ⟨c, _, hc⟩ := inL_mapL_inv hw
    obtain ⟨d, _, hd⟩ := inL_mapL_inv ht
    exact (omegaSelectedPrimitiveEdge_injective axis root w t c d (hc.symm.trans hd)).1

theorem omegaSectorLevelEdges_complete (axis : TreeN) (root : OmegaNode axis) (b : TreeN)
    (w : Word (Child b)) (c : Child b) :
    InL (omegaSelectedPrimitiveEdge axis root w c)
      (omegaSectorLevelEdges axis root b (Word.depth w)) := by
  unfold omegaSectorLevelEdges
  apply (inL_bindL_iff _ _ _).mpr
  exact ⟨w, omegaSectorWords_complete b w,
    inL_mapL (omegaSelectedPrimitiveEdge axis root w) (Child.mem_enum b c)⟩

theorem omegaSectorLevelEdges_energy (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaEnergyOn TreeN.zero (omegaMatchedSidePotential b z label amplitude)
      (omegaSectorLevelEdges TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n) =
    omegaMatchedSideShellEnergy b z label hl amplitude n := by
  unfold omegaEnergyOn omegaSectorLevelEdges omegaMatchedSideShellEnergy
  rw [sumL_bindL, ← omegaSectorWords_sum]
  apply sumL_congr
  intro w _
  rw [sectorSumMap, FinSum.sumC_eq_fold, ← sumL_eq_sumList]


theorem omegaMatchedSide_nonzero_edge_selected (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (v : OmegaNode TreeN.zero) (k : TreeN)
    (hne : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude) (v, k) ≠ 𝟘) :
    ∃ (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)),
      omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c = (v, k) := by
  cases v with
  | spine y =>
      have hz : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
          (OmegaNode.spine y, k) = 𝟘 := by
        change (𝟘 : QStar) + -omegaMatchedSidePotential b z label amplitude
          (omegaStep TreeN.zero (OmegaNode.spine y) k) = 𝟘
        by_cases hk : k = TreeN.zero
        · rw [hk]
          change (𝟘 : QStar) + -omegaMatchedSidePotential b z label amplitude
            (if h : TreeN.zero = TreeN.zero then OmegaNode.spine (y + TreeZ.oneZ)
              else OmegaNode.side y TreeN.zero h []) = 𝟘
          rw [dite_eq_left rfl]
          change (𝟘 : QStar) + -𝟘 = 𝟘
          rw [neg_zero, zero_add]
        · change (𝟘 : QStar) + -omegaMatchedSidePotential b z label amplitude
            (if h : k = TreeN.zero then OmegaNode.spine (y + TreeZ.oneZ)
              else OmegaNode.side y k h []) = 𝟘
          rw [dite_eq_right hk]
          change (𝟘 : QStar) + -(if y = z ∧ k = label then
            omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) []).2 amplitude else 𝟘) = 𝟘
          by_cases hmatch : y = z ∧ k = label
          · rw [ite_eq_left hmatch]
            change (𝟘 : QStar) + -omegaNoteSectorProfile b TreeN.zero amplitude = 𝟘
            rw [omegaNoteSectorProfile_zero, neg_zero, zero_add]
          · rw [ite_eq_right hmatch, neg_zero, zero_add]
      exact (hne hz).elim
  | side y d hd w =>
      by_cases hmatch : y = z ∧ d = label
      · obtain ⟨hy, hdlabel⟩ := hmatch
        subst y
        subst d
        have ha : (omegaSectorScan (TreeN.succ b) w).1 = true := by
          cases hs : (omegaSectorScan (TreeN.succ b) w).1 with
          | false =>
            have he := omegaMatchedSidePotential_frozen_constant b z label hl amplitude w k hs
            have hz : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
                (OmegaNode.side z label hl w, k) = 𝟘 := by
              change omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl w) +
                -omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl (k :: w)) = 𝟘
              rw [he, add_neg_cancel]
            exact (hne hz).elim
          | true => rfl
        have hk : TreeN.PathLT k (TreeN.succ b) := by
          by_cases hk : TreeN.PathLT k (TreeN.succ b)
          · exact hk
          · have he := omegaMatchedSidePotential_exit_constant b z label hl amplitude w k hk
            have hz : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
                (OmegaNode.side z label hl w, k) = 𝟘 := by
              change omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl w) +
                -omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl (k :: w)) = 𝟘
              rw [he, add_neg_cancel]
            exact (hne hz).elim
        obtain ⟨t, ht⟩ := (omegaSectorScan_active_iff_selected_image (TreeN.succ b) w).mp ha
        refine ⟨t, ⟨k, hk⟩, ?_⟩
        change (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) t, k) =
          (OmegaNode.side z label hl w, k)
        have hv : omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) t =
            OmegaNode.side z label hl (ArityEmbedding.wordOmega t) := by
          clear ht
          induction t with
          | nil => rfl
          | cons c t ih => rw [omegaSelectedWordNode_cons, ih]; rfl
        rw [hv, ht]
      · have hz : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
            (OmegaNode.side y d hd w, k) = 𝟘 := by
          change (if y = z ∧ d = label then
              omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2 amplitude else 𝟘) +
            -(if y = z ∧ d = label then
              omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (k :: w)).2 amplitude else 𝟘) = 𝟘
          rw [ite_eq_right hmatch, ite_eq_right hmatch, neg_zero, zero_add]
        exact (hne hz).elim


theorem omegaSectorLevelEdges_member (axis : TreeN) (root : OmegaNode axis) (b n : TreeN)
    (e : OmegaOrientedEdge axis) (he : InL e (omegaSectorLevelEdges axis root b n)) :
    ∃ (w : Word (Child b)) (c : Child b), Word.depth w = n ∧
      e = omegaSelectedPrimitiveEdge axis root w c := by
  obtain ⟨w, hw, hm⟩ := (inL_bindL_iff _ _ _).mp he
  obtain ⟨c, _, hc⟩ := inL_mapL_inv hm
  exact ⟨w, c, omegaSectorWords_depth b n w hw, hc⟩

def omegaSectorEdgeCut (axis : TreeN) (root : OmegaNode axis) (b : TreeN) :
    TreeN → List (OmegaOrientedEdge axis)
  | [] => []
  | _ :: n => appL (omegaSectorLevelEdges axis root b n) (omegaSectorEdgeCut axis root b n)

theorem omegaSectorEdgeCut_member (axis : TreeN) (root : OmegaNode axis) (b n : TreeN)
    (e : OmegaOrientedEdge axis) (he : InL e (omegaSectorEdgeCut axis root b n)) :
    ∃ (w : Word (Child b)) (c : Child b), TreeN.PathLT (Word.depth w) n ∧
      e = omegaSelectedPrimitiveEdge axis root w c := by
  induction n with
  | nil => exact he.elim
  | cons a n ih =>
      cases a
      change InL e (appL (omegaSectorLevelEdges axis root b n)
        (omegaSectorEdgeCut axis root b n)) at he
      cases inL_appL_cases _ _ he with
      | inl hm =>
        obtain ⟨w, c, hw, hc⟩ := omegaSectorLevelEdges_member axis root b n e hm
        refine ⟨w, c, ?_, hc⟩
        rw [hw]
        exact TreeN.lt_succ_self n
      | inr hm =>
        obtain ⟨w, c, hw, hc⟩ := ih hm
        exact ⟨w, c, TreeN.lt_trans hw (TreeN.lt_succ_self n), hc⟩

theorem omegaSectorEdgeCut_nodup (axis : TreeN) (root : OmegaNode axis) (b n : TreeN) :
    NodupL (omegaSectorEdgeCut axis root b n) := by
  induction n with
  | nil => exact trivial
  | cons a n ih =>
      cases a
      change NodupL (appL (omegaSectorLevelEdges axis root b n) (omegaSectorEdgeCut axis root b n))
      apply nodup_appL_of_disj _ _ (omegaSectorLevelEdges_nodup axis root b n) ih
      intro e he hf
      obtain ⟨w, c, hw, heq⟩ := omegaSectorLevelEdges_member axis root b n e he
      obtain ⟨t, d, ht, hteq⟩ := omegaSectorEdgeCut_member axis root b n e hf
      have hwt := (omegaSelectedPrimitiveEdge_injective axis root w t c d (heq.symm.trans hteq)).1
      rw [← hwt, hw] at ht
      exact TreeN.lt_irrefl n ht

theorem omegaSectorEdgeCut_contains (axis : TreeN) (root : OmegaNode axis) (b n : TreeN)
    (w : Word (Child b)) (c : Child b) (h : TreeN.PathLT (Word.depth w) n) :
    InL (omegaSelectedPrimitiveEdge axis root w c) (omegaSectorEdgeCut axis root b n) := by
  induction n with
  | nil => exact (TreeN.not_lt_zero _ h).elim
  | cons a n ih =>
      cases a
      change TreeN.PathLT (Word.depth w) (TreeN.succ n) at h
      change InL (omegaSelectedPrimitiveEdge axis root w c)
        (appL (omegaSectorLevelEdges axis root b n) (omegaSectorEdgeCut axis root b n))
      cases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h) with
      | inl he =>
        apply inL_appL_left
        rw [← he]
        exact omegaSectorLevelEdges_complete axis root b w c
      | inr ht =>
        exact inL_appL_right _ (ih ht)

theorem omegaSectorEdgeCut_nested (axis : TreeN) (root : OmegaNode axis) (b n m : TreeN)
    (h : TreeN.PathLE n m) (e : OmegaOrientedEdge axis)
    (he : InL e (omegaSectorEdgeCut axis root b n)) :
    InL e (omegaSectorEdgeCut axis root b m) := by
  obtain ⟨w, c, hd, rfl⟩ := omegaSectorEdgeCut_member axis root b n e he
  exact omegaSectorEdgeCut_contains axis root b m w c (TreeN.lt_of_lt_of_le hd h)


theorem omegaMatchedSide_finite_sample_covered (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∃ n, ∀ e, InL e F → omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude) e ≠ 𝟘 →
      InL e (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n) := by
  letI : DecidableEq QStar := fun x y => LocalStar.decEqK x y
  induction F with
  | nil =>
      exact ⟨TreeN.zero, fun _ h => h.elim⟩
  | cons edge F ih =>
      obtain ⟨n, hn⟩ := ih
      by_cases he : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude) edge = 𝟘
      · refine ⟨n, ?_⟩
        intro e hm hne
        cases hm with
        | inl hx => rw [hx] at hne; exact (hne he).elim
        | inr hx => exact hn e hx hne
      · obtain ⟨w, c, hw⟩ := omegaMatchedSide_nonzero_edge_selected b z label hl amplitude edge.1 edge.2 he
        change omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c = edge at hw
        let N := TreeN.succ (Word.depth w) + n
        have hN : TreeN.PathLE n N := by
          change TreeN.PathLE n (TreeN.succ (Word.depth w) + n)
          rw [CSR.add_comm]
          exact TreeN.le_add n _
        refine ⟨N, ?_⟩
        intro e hm hne
        cases hm with
        | inl hx =>
          rw [hx, ← hw]
          apply omegaSectorEdgeCut_contains
          exact TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) (TreeN.le_add _ _)
        | inr hx =>
          exact omegaSectorEdgeCut_nested _ _ _ _ _ hN e (hn e hx hne)


theorem sectorSum_le_cover {α : Type} [DecidableEq α] (F A : List α) (f : α → QStar)
    (hF : NodupL F) (hA : NodupL A)
    (hnonneg : ∀ e, 𝟘 ≤ f e)
    (hzero : ∀ e, InL e F → ¬ InL e A → f e = 𝟘) :
    sumL F f ≤ sumL A f := by
  have he : sumL F f = sumL F (fun x => sumL A (fun y => pt x y * f y)) := by
    apply sumL_congr
    intro x hx
    cases hm : memB x A with
    | true => exact (sumL_pt_mem hA ((memB_iff x A).mp hm) f).symm
    | false =>
      have ha := (memB_false_iff x A).mp hm
      rw [sumL_pt_not_mem hA ha f, hzero x hx ha]
  rw [he, sumL_swap]
  apply sumL_le
  intro y _
  have hs : sumL F (fun x => pt x y * f y) = ind (memB y F) * f y := by
    rw [sumL_congr (g := fun x => pt y x * f y) (fun x _ => by rw [pt_comm]), sumL_pt hF]
  rw [hs]
  cases hm : memB y F with
  | false =>
      rw [ind_false, zero_mul]
      exact hnonneg y
  | true =>
      rw [ind_true, one_mul]
      exact TOField.le_refl _

theorem omegaMatchedSide_finite_sample_energy_bound (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) :
    ∃ n, omegaEnergyOn TreeN.zero (omegaMatchedSidePotential b z label amplitude) F ≤
      omegaEnergyOn TreeN.zero (omegaMatchedSidePotential b z label amplitude)
        (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n) := by
  letI : DecidableEq QStar := fun x y => LocalStar.decEqK x y
  obtain ⟨n, hn⟩ := omegaMatchedSide_finite_sample_covered b z label hl amplitude F
  refine ⟨n, ?_⟩
  unfold omegaEnergyOn
  apply sectorSum_le_cover _ _ _ hF (omegaSectorEdgeCut_nodup _ _ _ _)
  · intro e
    unfold omegaEdgeCost
    exact mul_self_nonneg _
  · intro e he hncut
    have hz : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude) e = 𝟘 := by
      by_cases hz : omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude) e = 𝟘
      · exact hz
      · exact (hncut (hn e he hz)).elim
    unfold omegaEdgeCost
    rw [hz, zero_mul]

end Rootless
end LocalStar
