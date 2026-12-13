import Rootless_Global.G733GreenPrimitiveDifference
import Rootless_Global.G194AnchoredGreenDualReconstruction
import LocalStar.Classification

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

private theorem r190_sum_indicator_count {α : Type} (p : α → Bool) (L : List α) :
    sumL L (fun e => if p e then (𝟙 : QStar) else 𝟘) = natCast (countP p L) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
      cases hb : p e with
      | false =>
          rw [sumL_cons, countP, hb]
          change (𝟘 : QStar) + sumL L (fun f => if p f then 𝟙 else 𝟘) = natCast (countP p L)
          rw [zero_add, ih]
      | true =>
          rw [sumL_cons, countP, hb]
          change (𝟙 : QStar) + sumL L (fun f => if p f then 𝟙 else 𝟘) = natCast (TreeN.succ (countP p L))
          rw [ih] <;> rfl

private theorem r190_left_drop_indicator (a s t : OmegaNode TreeN.zero)
    (p : OmegaConfluentPath a t) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaUpEdges a p.leftLength)) :
    omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a s) e =
      if memB e (omegaComputedPairHullEdges a s) then 𝟙 else 𝟘 := by
  have ha := omegaUpEdges_child_inCone a p.leftLength e he
  cases hm : memB e (omegaComputedPairHullEdges a s) with
  | false =>
      have hs : ¬ omegaEdgeSeparatesTerminals e.1 e.2 a s := by
        intro h
        have hi := (omegaComputedPairHullEdges_mem_iff a s e).mpr h
        have hb := (memB_iff e _).mpr hi
        rw [hm] at hb
        cases hb
      rw [(r189Green_edge_drop_zero_iff a s e).mpr hs] <;> rfl
  | true =>
      have hs := (omegaComputedPairHullEdges_mem_iff a s e).mp ((memB_iff e _).mp hm)
      have hn : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) s := by
        cases hs with
        | inl h => exact (h.1 ha).elim
        | inr h => exact h.2
      rw [r189Green_edge_drop, omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 a ha,
        omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 s hn, neg_zero, add_zero] <;> rfl

private theorem r190_right_drop_indicator (a s t : OmegaNode TreeN.zero)
    (p : OmegaConfluentPath a t) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaUpEdges t p.rightLength)) :
    -omegaEdgeDrop TreeN.zero (omegaGreenUnitColumn a s) e =
      if memB e (omegaComputedPairHullEdges a s) then 𝟙 else 𝟘 := by
  have ht := omegaUpEdges_child_inCone t p.rightLength e he
  have hsep := omegaConfluentPath_edges_separate a t p e
    (inL_appL_right (omegaUpEdges a p.leftLength) he)
  have ha : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) a := by
    cases hsep with
    | inl h => exact h.1
    | inr h => exact (h.2 ht).elim
  cases hm : memB e (omegaComputedPairHullEdges a s) with
  | false =>
      have hs : ¬ omegaEdgeSeparatesTerminals e.1 e.2 a s := by
        intro h
        have hi := (omegaComputedPairHullEdges_mem_iff a s e).mpr h
        have hb := (memB_iff e _).mpr hi
        rw [hm] at hb
        cases hb
      rw [(r189Green_edge_drop_zero_iff a s e).mpr hs, neg_zero] <;> rfl
  | true =>
      have hs := (omegaComputedPairHullEdges_mem_iff a s e).mp ((memB_iff e _).mp hm)
      have hp : OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) s := by
        cases hs with
        | inl h => exact h.2
        | inr h => exact (ha h.1).elim
      rw [r189Green_edge_drop, omegaPrimitiveCutPotential_outside e.1 e.2 𝟘 𝟙 a ha,
        omegaPrimitiveCutPotential_inside e.1 e.2 𝟘 𝟙 s hp, zero_add, neg_neg] <;> rfl

def r190CommonAnchorEdges (a s t : OmegaNode TreeN.zero) : TreeN :=
  countP (fun e => memB e (omegaComputedPairHullEdges a s)) (omegaComputedPairHullEdges a t)

theorem r190Green_anchor_zero (a s : OmegaNode TreeN.zero) :
    omegaGreenUnitColumn a s a = 𝟘 := by
  by_cases h : a = s
  · subst s
    exact omegaGreenUnitColumn_self_zero a a
  · exact omegaGreenUnitColumn_anchor_zero a s h

theorem r190Green_common_edge_count (a s t : OmegaNode TreeN.zero) :
    omegaGreenUnitColumn a s t = natCast (r190CommonAnchorEdges a s t) := by
  let p := omegaComputedConfluentPath a t
  let U := omegaGreenUnitColumn a s
  let L := omegaUpEdges a p.leftLength
  let R := omegaUpEdges t p.rightLength
  let f : OmegaOrientedEdge TreeN.zero → QStar := fun e =>
    if memB e (omegaComputedPairHullEdges a s) then 𝟙 else 𝟘
  have h := omegaConfluentPath_drop_identity a t p U
  change sumL R (omegaEdgeDrop TreeN.zero U) + -sumL L (omegaEdgeDrop TreeN.zero U) = U a + -U t at h
  have hn := congrArg (fun z : QStar => -z) h
  rw [LocalStar.neg_sub_eq (sumL R (omegaEdgeDrop TreeN.zero U)) (sumL L (omegaEdgeDrop TreeN.zero U)),
    LocalStar.neg_sub_eq (U a) (U t)] at hn
  have hzero : U a = 𝟘 := r190Green_anchor_zero a s
  rw [hzero, neg_zero, add_zero] at hn
  have hl : sumL L (omegaEdgeDrop TreeN.zero U) = sumL L f := by
    apply sumL_congr
    intro e he
    exact r190_left_drop_indicator a s t p e he
  have hr : sumL R (fun e => -omegaEdgeDrop TreeN.zero U e) = sumL R f := by
    apply sumL_congr
    intro e he
    exact r190_right_drop_indicator a s t p e he
  change U t = natCast (countP (fun e => memB e (omegaComputedPairHullEdges a s)) (appL L R))
  calc
    U t = sumL L (omegaEdgeDrop TreeN.zero U) + -sumL R (omegaEdgeDrop TreeN.zero U) := hn.symm
    _ = sumL L f + sumL R f := by rw [hl, ← sumL_neg, hr]
    _ = sumL (appL L R) f := (sumL_appL L R f).symm
    _ = _ := r190_sum_indicator_count _ _

theorem r190CommonAnchorEdges_symmetric (a s t : OmegaNode TreeN.zero) :
    r190CommonAnchorEdges a s t = r190CommonAnchorEdges a t s := by
  apply natCast_injective (K := QStar)
  rw [← r190Green_common_edge_count a s t, ← r190Green_common_edge_count a t s]
  exact omegaGreenUnitColumn_symmetric_unconditional a s t

theorem r190CommonAnchorEdges_diagonal (a t : OmegaNode TreeN.zero) :
    r190CommonAnchorEdges a t t = omegaComputedDistance a t := by
  apply natCast_injective (K := QStar)
  rw [← r190Green_common_edge_count a t t, omegaGreen_diagonal_unconditional]

theorem r190DtN_matrix_action (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (g : OmegaNode TreeN.zero → QStar) (w : OmegaNode TreeN.zero) :
    omegaIndependentBoundaryCurrentValue a B ha g (omegaTerminalImpulse w) =
      sumL B (fun v => g v * omegaFiniteDtNMatrix a B ha v w) := by
  calc
    omegaIndependentBoundaryCurrentValue a B ha g (omegaTerminalImpulse w) =
        omegaIndependentBoundaryCurrentValue a B ha (omegaTerminalImpulse w) g :=
      omegaCurrentValue_symmetric a B ha g (omegaTerminalImpulse w)
    _ = omegaIndependentBoundaryCurrentValue a B ha (omegaTerminalImpulse w)
        (fun x => sumL B (fun v => g v * omegaTerminalImpulse v x)) :=
      omegaCurrentValue_test_trace_congr a B ha (omegaTerminalImpulse w) g _
        (fun x hx => (omegaTerminalImpulse_spans_trace B hn g x hx).symm)
    _ = sumL B (fun v => g v * omegaIndependentBoundaryCurrentValue a B ha
        (omegaTerminalImpulse w) (omegaTerminalImpulse v)) :=
      omegaCurrentValue_test_impulse_sum a B ha (omegaTerminalImpulse w) g B
    _ = _ := by
      apply sumL_congr
      intro v hv
      unfold omegaFiniteDtNMatrix
      rw [omegaCurrentValue_symmetric a B ha (omegaTerminalImpulse w) (omegaTerminalImpulse v)]

theorem r190DtN_green_column_action (a t : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (ht : InL t B) (hat : a ≠ t) (w : OmegaNode TreeN.zero) (hwa : w ≠ a) :
    sumL B (fun v => omegaGreenUnitColumn a t v * omegaFiniteDtNMatrix a B ha v w) =
      omegaTerminalImpulse t w := by
  have hsub : ∀ x, InL x [a, t] → InL x B := by
    intro x hx
    cases hx with
    | inl he => rw [he]; exact ha
    | inr hr =>
        cases hr with
        | inl he => rw [he]; exact ht
        | inr hnil => exact hnil.elim
  rw [← r190DtN_matrix_action a B ha hn]
  exact omegaGreenUnitColumn_current_nonanchor a t hat B hsub w hwa

theorem r190DtN_green_column_unique (a t : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (ht : InL t B) (hat : a ≠ t) (g : OmegaNode TreeN.zero → QStar)
    (hg : g a = 𝟘)
    (hm : ∀ w, InL w B → w ≠ a →
      sumL B (fun v => g v * omegaFiniteDtNMatrix a B ha v w) = omegaTerminalImpulse t w) :
    ∀ x, InL x B → g x = omegaGreenUnitColumn a t x := by
  apply omegaCurrentValue_nonanchor_equal_anchored a B ha hn g (omegaGreenUnitColumn a t) hg
    (r190Green_anchor_zero a t)
  intro w hw hwa
  rw [r190DtN_matrix_action a B ha hn g w,
    r190DtN_matrix_action a B ha hn (omegaGreenUnitColumn a t) w,
    hm w hw hwa, r190DtN_green_column_action a t B ha hn ht hat w hwa]

theorem r190DtN_inverse_columns (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (G : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hrow : ∀ x, InL x B → G a x = 𝟘)
    (hcol : ∀ t, InL t B → G t a = 𝟘)
    (hmat : ∀ t, InL t B → t ≠ a → ∀ w, InL w B → w ≠ a →
      sumL B (fun v => G t v * omegaFiniteDtNMatrix a B ha v w) = omegaTerminalImpulse t w)
    (t x : OmegaNode TreeN.zero) (ht : InL t B) (hx : InL x B) :
    G t x = omegaGreenUnitColumn a t x := by
  by_cases h : t = a
  · subst t
    rw [hrow x hx, omegaGreenUnitColumn_self_zero]
  · exact r190DtN_green_column_unique a t B ha hn ht (Ne.symm h) (G t)
      (hcol t ht) (hmat t ht h) x hx

theorem r190DtN_inverse_recovers_distance (a : OmegaNode TreeN.zero)
    (B : List (OmegaNode TreeN.zero)) (ha : InL a B) (hn : NodupL B)
    (G : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hrow : ∀ x, InL x B → G a x = 𝟘)
    (hcol : ∀ t, InL t B → G t a = 𝟘)
    (hmat : ∀ t, InL t B → t ≠ a → ∀ w, InL w B → w ≠ a →
      sumL B (fun v => G t v * omegaFiniteDtNMatrix a B ha v w) = omegaTerminalImpulse t w)
    (s t : OmegaNode TreeN.zero) (hs : InL s B) (ht : InL t B) :
    natCast (omegaComputedDistance s t) =
      G s s + G t t + -(G s t + G s t) := by
  have h := r190DtN_inverse_columns a B ha hn G hrow hcol hmat
  rw [h s s hs hs, h t t ht ht, h s t hs ht]
  exact omegaGreen_recovers_terminal_distance a s t

end Rootless
end LocalStar
