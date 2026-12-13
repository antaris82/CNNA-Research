import Rootless_Global.G0vFiniteWalkCuts

open ListOps

namespace LocalStar
namespace Rootless

def omegaPairSeparatesDecidable (e : OmegaOrientedEdge TreeN.zero)
    (u v : OmegaNode TreeN.zero) :
    Decidable (omegaEdgeSeparatesTerminals e.1 e.2 u v) := by
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) u) :=
    omegaConeDecidable (omegaStep TreeN.zero e.1 e.2) u
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero e.1 e.2) v) :=
    omegaConeDecidable (omegaStep TreeN.zero e.1 e.2) v
  unfold omegaEdgeSeparatesTerminals
  exact inferInstance

def omegaPairSeparatingEdges (u v : OmegaNode TreeN.zero) :
    List (OmegaOrientedEdge TreeN.zero) → List (OmegaOrientedEdge TreeN.zero)
  | [] => []
  | e :: es =>
      letI : Decidable (omegaEdgeSeparatesTerminals e.1 e.2 u v) :=
        omegaPairSeparatesDecidable e u v
      if omegaEdgeSeparatesTerminals e.1 e.2 u v then
        e :: omegaPairSeparatingEdges u v es
      else omegaPairSeparatingEdges u v es

theorem omegaPairSeparatingEdges_mem_iff (u v : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    InL e (omegaPairSeparatingEdges u v F) ↔
      InL e F ∧ omegaEdgeSeparatesTerminals e.1 e.2 u v := by
  induction F with
  | nil =>
      constructor
      · intro h
        exact h.elim
      · intro h
        exact h.1.elim
  | cons f F ih =>
      letI : Decidable (omegaEdgeSeparatesTerminals f.1 f.2 u v) :=
        omegaPairSeparatesDecidable f u v
      by_cases hf : omegaEdgeSeparatesTerminals f.1 f.2 u v
      · rw [omegaPairSeparatingEdges, ite_eq_left hf]
        constructor
        · intro h
          cases h with
          | inl he =>
              subst e
              exact ⟨Or.inl rfl, hf⟩
          | inr he =>
              have hp := ih.mp he
              exact ⟨Or.inr hp.1, hp.2⟩
        · intro h
          cases h.1 with
          | inl he => exact Or.inl he
          | inr he => exact Or.inr (ih.mpr ⟨he, h.2⟩)
      · rw [omegaPairSeparatingEdges, ite_eq_right hf]
        constructor
        · intro h
          have hp := ih.mp h
          exact ⟨Or.inr hp.1, hp.2⟩
        · intro h
          cases h.1 with
          | inl he =>
              subst e
              exact (hf h.2).elim
          | inr he => exact ih.mpr ⟨he, h.2⟩

theorem omegaPairSeparatingEdges_nodup (u v : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    NodupL (omegaPairSeparatingEdges u v F) := by
  revert hF
  induction F with
  | nil =>
      intro _
      exact trivial
  | cons e F ih =>
      intro hF
      letI : Decidable (omegaEdgeSeparatesTerminals e.1 e.2 u v) :=
        omegaPairSeparatesDecidable e u v
      by_cases he : omegaEdgeSeparatesTerminals e.1 e.2 u v
      · rw [omegaPairSeparatingEdges, ite_eq_left he]
        constructor
        · intro hm
          exact hF.1 ((omegaPairSeparatingEdges_mem_iff u v F e).mp hm).1
        · exact ih hF.2
      · rw [omegaPairSeparatingEdges, ite_eq_right he]
        exact ih hF.2

theorem omega_exact_finite_pair_separating_edges (u v : OmegaNode TreeN.zero) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      ∀ e : OmegaOrientedEdge TreeN.zero,
        InL e F ↔ omegaEdgeSeparatesTerminals e.1 e.2 u v := by
  obtain ⟨F, hnodup, hF⟩ := omega_nodup_finite_terminal_separating_edges [u, v]
  refine ⟨omegaPairSeparatingEdges u v F, omegaPairSeparatingEdges_nodup u v F hnodup, ?_⟩
  intro e
  obtain ⟨cut, cutDir⟩ := e
  constructor
  · intro h
    exact ((omegaPairSeparatingEdges_mem_iff u v F (cut, cutDir)).mp h).2
  · intro h
    apply (omegaPairSeparatingEdges_mem_iff u v F (cut, cutDir)).mpr
    constructor
    · exact hF u (Or.inl rfl) v (Or.inr (Or.inl rfl)) cut cutDir h
    · exact h

theorem omega_exact_anchor_terminal_separating_edges
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero)) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      ∀ e : OmegaOrientedEdge TreeN.zero,
        InL e F ↔ ∃ v, InL v vs ∧
          omegaEdgeSeparatesTerminals e.1 e.2 anchor v := by
  induction vs with
  | nil =>
      refine ⟨[], trivial, ?_⟩
      intro e
      constructor
      · intro h
        exact h.elim
      · intro h
        obtain ⟨v, hv, _⟩ := h
        exact hv.elim
  | cons v vs ih =>
      obtain ⟨F, _, hF⟩ := omega_exact_finite_pair_separating_edges anchor v
      obtain ⟨G, _, hG⟩ := ih
      refine ⟨FTree.dedupL (appL F G), FTree.nodup_dedupL _, ?_⟩
      intro e
      constructor
      · intro h
        have hm := (FTree.mem_dedupL (appL F G) e).mp h
        cases inL_appL_cases F G hm with
        | inl he => exact ⟨v, Or.inl rfl, (hF e).mp he⟩
        | inr he =>
            obtain ⟨w, hw, hs⟩ := (hG e).mp he
            exact ⟨w, Or.inr hw, hs⟩
      · intro h
        obtain ⟨w, hw, hs⟩ := h
        apply (FTree.mem_dedupL (appL F G) e).mpr
        cases hw with
        | inl hw =>
            subst w
            exact inL_appL_left G ((hF e).mpr hs)
        | inr hw =>
            exact inL_appL_right F ((hG e).mpr ⟨w, hw, hs⟩)

theorem omega_terminal_separation_iff_anchor
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (e : OmegaOrientedEdge TreeN.zero) :
    (∃ u, InL u vs ∧ ∃ v, InL v vs ∧
      omegaEdgeSeparatesTerminals e.1 e.2 u v) ↔
    (∃ v, InL v vs ∧ omegaEdgeSeparatesTerminals e.1 e.2 anchor v) := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, hs⟩ := h
    let root := omegaStep TreeN.zero e.1 e.2
    letI : Decidable (OmegaInCone TreeN.zero root anchor) :=
      omegaConeDecidable root anchor
    by_cases hin : OmegaInCone TreeN.zero root anchor
    · cases hs with
      | inl hs => exact ⟨u, hu, Or.inr ⟨hin, hs.1⟩⟩
      | inr hs => exact ⟨v, hv, Or.inr ⟨hin, hs.2⟩⟩
    · cases hs with
      | inl hs => exact ⟨v, hv, Or.inl ⟨hin, hs.2⟩⟩
      | inr hs => exact ⟨u, hu, Or.inl ⟨hin, hs.1⟩⟩
  · intro h
    obtain ⟨v, hv, hs⟩ := h
    exact ⟨anchor, ha, v, hv, hs⟩

theorem omega_exact_finite_terminal_separating_edges
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      ∀ e : OmegaOrientedEdge TreeN.zero,
        InL e F ↔ ∃ u, InL u vs ∧ ∃ v, InL v vs ∧
          omegaEdgeSeparatesTerminals e.1 e.2 u v := by
  obtain ⟨F, hnodup, hF⟩ := omega_exact_anchor_terminal_separating_edges anchor vs
  refine ⟨F, hnodup, ?_⟩
  intro e
  exact (hF e).trans (omega_terminal_separation_iff_anchor anchor vs ha e).symm

end Rootless
end LocalStar
