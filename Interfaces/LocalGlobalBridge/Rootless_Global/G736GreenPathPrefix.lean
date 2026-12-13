import Rootless_Global.G735GreenMedianReconstruction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

private theorem r192Count_full_iff {α : Type} (p : α → Bool) (L : List α) :
    countP p L = countL L ↔ ∀ e, InL e L → p e = true := by
  induction L with
  | nil => exact ⟨fun _ _ h => h.elim, fun _ => rfl⟩
  | cons e L ih =>
    cases hp : p e with
    | true =>
      constructor
      · intro h f hf
        change (match p e with | true => TreeN.succ (countP p L) | false => countP p L) = TreeN.succ (countL L) at h
        rw [hp] at h
        cases hf with
        | inl he => rw [he, hp]
        | inr he => exact ih.mp (TreeN.succ_injective h) f he
      · intro h
        have ht := ih.mpr (fun f hf => h f (Or.inr hf))
        change (match p e with | true => TreeN.succ (countP p L) | false => countP p L) = TreeN.succ (countL L)
        rw [hp, ht]
    | false =>
      constructor
      · intro h
        change (match p e with | true => TreeN.succ (countP p L) | false => countP p L) = TreeN.succ (countL L) at h
        rw [hp] at h
        change countP p L = TreeN.succ (countL L) at h
        have hl : TreeN.PathLE (countP p L) (countL L) := by
          rw [← countP_add_not p L]
          exact TreeN.le_add _ _
        rw [h] at hl
        exact (TreeN.not_lt_of_le hl (TreeN.lt_succ_self _)).elim
      · intro h
        have he := h e (Or.inl rfl)
        rw [hp] at he
        exact nomatch he

def r192PathPrefix (a t x : OmegaNode TreeN.zero) : Prop :=
  ∀ e, InL e (omegaComputedPairHullEdges a x) → InL e (omegaComputedPairHullEdges a t)

theorem r192PathPrefix_iff_count (a t x : OmegaNode TreeN.zero) :
    r192PathPrefix a t x ↔ r190CommonAnchorEdges a t x = omegaComputedDistance a x := by
  rw [← r191PairHull_count a x]
  exact ⟨fun h => (r192Count_full_iff _ _).mpr (fun e he => (memB_iff e _).mpr (h e he)),
    fun h e he => (memB_iff e _).mp ((r192Count_full_iff _ _).mp h e he)⟩

theorem r192PathPrefix_depth_le (a t x : OmegaNode TreeN.zero)
    (h : r192PathPrefix a t x) :
    TreeN.PathLE (omegaComputedDistance a x) (omegaComputedDistance a t) := by
  rw [← (r192PathPrefix_iff_count a t x).mp h, r190CommonAnchorEdges_symmetric a t x,
    ← r191PairHull_count a t]
  unfold r190CommonAnchorEdges
  rw [← countP_add_not (fun e => memB e (omegaComputedPairHullEdges a x))
    (omegaComputedPairHullEdges a t)]
  exact TreeN.le_add _ _

private theorem r192FarLaminar (a t : OmegaNode TreeN.zero)
    (e f : OmegaOrientedEdge TreeN.zero)
    (he : omegaEdgeSeparatesTerminals e.1 e.2 a t)
    (hf : omegaEdgeSeparatesTerminals f.1 f.2 a t) :
    (∀ x, omegaEdgeSeparatesTerminals e.1 e.2 a x → omegaEdgeSeparatesTerminals f.1 f.2 a x) ∨
    (∀ x, omegaEdgeSeparatesTerminals f.1 f.2 a x → omegaEdgeSeparatesTerminals e.1 e.2 a x) := by
  let r := omegaStep TreeN.zero e.1 e.2
  let s := omegaStep TreeN.zero f.1 f.2
  let R := OmegaInCone TreeN.zero r
  let S := OmegaInCone TreeN.zero s
  change (¬ R a ∧ R t) ∨ (R a ∧ ¬ R t) at he
  change (¬ S a ∧ S t) ∨ (S a ∧ ¬ S t) at hf
  change (∀ x, ((¬ R a ∧ R x) ∨ (R a ∧ ¬ R x)) → ((¬ S a ∧ S x) ∨ (S a ∧ ¬ S x))) ∨
    (∀ x, ((¬ S a ∧ S x) ∨ (S a ∧ ¬ S x)) → ((¬ R a ∧ R x) ∨ (R a ∧ ¬ R x)))
  have rToS (h : OmegaInCone TreeN.zero s r) : ∀ x, R x → S x :=
    fun x hx => omegaConfluentCone_trans s r x h hx
  have sToR (h : OmegaInCone TreeN.zero r s) : ∀ x, S x → R x :=
    fun x hx => omegaConfluentCone_trans r s x h hx
  cases he with
  | inl hr =>
    cases hf with
    | inl hs =>
      cases r191Cone_common_ancestor_comparable r s t hr.2 hs.2 with
      | inl hc => exact Or.inr (fun x hx => hx.elim
          (fun h => Or.inl ⟨hr.1, sToR hc x h.2⟩) (fun h => (hs.1 h.1).elim))
      | inr hc => exact Or.inl (fun x hx => hx.elim
          (fun h => Or.inl ⟨hs.1, rToS hc x h.2⟩) (fun h => (hr.1 h.1).elim))
    | inr hs =>
      apply Or.inl
      intro x hx
      refine Or.inr ⟨hs.1, ?_⟩
      intro hS
      have hR : R x := hx.elim (fun h => h.2) (fun h => (hr.1 h.1).elim)
      exact (r191Cone_common_ancestor_comparable r s x hR hS).elim
        (fun hc => hr.1 (sToR hc a hs.1)) (fun hc => hs.2 (rToS hc t hr.2))
  | inr hr =>
    cases hf with
    | inl hs =>
      apply Or.inr
      intro x hx
      refine Or.inr ⟨hr.1, ?_⟩
      intro hR
      have hS : S x := hx.elim (fun h => h.2) (fun h => (hs.1 h.1).elim)
      exact (r191Cone_common_ancestor_comparable r s x hR hS).elim
        (fun hc => hr.2 (sToR hc t hs.2)) (fun hc => hs.1 (rToS hc a hr.1))
    | inr hs =>
      cases r191Cone_common_ancestor_comparable r s a hr.1 hs.1 with
      | inl hc => exact Or.inl (fun x hx => hx.elim
          (fun h => (h.1 hr.1).elim) (fun h => Or.inr ⟨hs.1, fun hS => h.2 (sToR hc x hS)⟩))
      | inr hc => exact Or.inr (fun x hx => hx.elim
          (fun h => (h.1 hs.1).elim) (fun h => Or.inr ⟨hr.1, fun hR => h.2 (rToS hc x hR)⟩))

theorem r192PathPrefix_of_depth_le (a t x y : OmegaNode TreeN.zero)
    (hx : r192PathPrefix a t x) (hy : r192PathPrefix a t y)
    (hdepth : TreeN.PathLE (omegaComputedDistance a x) (omegaComputedDistance a y)) :
    r192PathPrefix a y x := by
  intro e he
  letI : Decidable (InL e (omegaComputedPairHullEdges a y)) := decidable_of_iff _ (memB_iff e _)
  by_cases h : InL e (omegaComputedPairHullEdges a y)
  · exact h
  · have hrev : r192PathPrefix a x y := by
      intro f hf
      have hm := r192FarLaminar a t e f
        ((omegaComputedPairHullEdges_mem_iff a t e).mp (hx e he))
        ((omegaComputedPairHullEdges_mem_iff a t f).mp (hy f hf))
      cases hm with
      | inl hEF =>
        exact (omegaComputedPairHullEdges_mem_iff a x f).mpr
          (hEF x ((omegaComputedPairHullEdges_mem_iff a x e).mp he))
      | inr hFE =>
        exact (h ((omegaComputedPairHullEdges_mem_iff a y e).mpr
          (hFE y ((omegaComputedPairHullEdges_mem_iff a y f).mp hf)))).elim
    have hd := TreeN.le_antisymm hdepth (r192PathPrefix_depth_le a x y hrev)
    have hc := (r192PathPrefix_iff_count a x y).mp hrev
    rw [r190CommonAnchorEdges_symmetric, ← hd] at hc
    exact (h ((r192PathPrefix_iff_count a y x).mpr hc e he)).elim

theorem r192PathPrefix_antisymm (a x y : OmegaNode TreeN.zero)
    (hx : r192PathPrefix a y x) (hy : r192PathPrefix a x y) : x = y := by
  have hd := TreeN.le_antisymm (r192PathPrefix_depth_le a y x hx) (r192PathPrefix_depth_le a x y hy)
  have hc := (r192PathPrefix_iff_count a x y).mp hy
  have hzero : (natCast (omegaComputedDistance x y) : QStar) = 𝟘 := by
    rw [omegaGreen_recovers_terminal_distance a x y,
      omegaGreen_diagonal_unconditional, omegaGreen_diagonal_unconditional,
      r190Green_common_edge_count, hc, hd, add_neg_cancel]
  by_cases h : x = y
  · exact h
  · have hp := omegaComputedDistance_cast_positive x y h
    rw [hzero] at hp
    exact (TOField.lt_irrefl _ hp).elim

theorem r192Median_prefix (a s t : OmegaNode TreeN.zero) :
    r192PathPrefix a s (r191Median a s t) ∧ r192PathPrefix a t (r191Median a s t) :=
  ⟨fun e h => ((r191Median_common_path a s t e).mp h).1,
    fun e h => ((r191Median_common_path a s t e).mp h).2⟩

theorem r192Prefix_code_eq (a s t x y : OmegaNode TreeN.zero)
    (hx : r192PathPrefix a s x) (hy : r192PathPrefix a t y) :
    x = y ↔ omegaComputedDistance a x = omegaComputedDistance a y ∧
      TreeN.PathLE (omegaComputedDistance a x) (r190CommonAnchorEdges a s t) := by
  constructor
  · intro h
    subst y
    have hm : r192PathPrefix a (r191Median a s t) x := fun e he =>
      (r191Median_common_path a s t e).mpr ⟨hx e he, hy e he⟩
    refine ⟨rfl, ?_⟩
    rw [← r191Median_distance a s t]
    exact r192PathPrefix_depth_le a _ x hm
  · intro h
    let m := r191Median a s t
    have hm := r192Median_prefix a s t
    have hd : TreeN.PathLE (omegaComputedDistance a x) (omegaComputedDistance a m) := by
      rw [r191Median_distance]
      exact h.2
    have hx' := r192PathPrefix_of_depth_le a s x m hx hm.1 hd
    have hdy : TreeN.PathLE (omegaComputedDistance a y) (omegaComputedDistance a m) := by
      rw [← h.1]
      exact hd
    have hy' := r192PathPrefix_of_depth_le a t y m hy hm.2 hdy
    apply r192PathPrefix_antisymm a x y
    · apply r192PathPrefix_of_depth_le a m x y hx' hy'
      rw [h.1]
      exact TreeN.le_refl _
    · apply r192PathPrefix_of_depth_le a m y x hy' hx'
      rw [h.1]
      exact TreeN.le_refl _

end Rootless
end LocalStar
