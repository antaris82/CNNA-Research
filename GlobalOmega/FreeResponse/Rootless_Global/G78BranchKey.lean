import Rootless_Global.G75HullBranchSeparation

open ListOps

namespace LocalStar
namespace Rootless

inductive OmegaBranchKey where
  | center
  | parent
  | child (label : TreeN)
  deriving DecidableEq

def omegaFirstChildLabel (w : OmegaNode TreeN.zero) :
    List (OmegaOrientedEdge TreeN.zero) → Option TreeN
  | [] => none
  | e :: es =>
      if e.1 = w then some e.2 else omegaFirstChildLabel w es

theorem omegaFirstChildLabel_some_mem (w : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (c : TreeN)
    (h : omegaFirstChildLabel w F = some c) : InL (w, c) F := by
  revert h
  induction F with
  | nil =>
      intro h
      cases h
  | cons e F ih =>
      intro h
      obtain ⟨p, d⟩ := e
      by_cases hp : p = w
      · change (if p = w then some d else omegaFirstChildLabel w F) = some c at h
        rw [ite_eq_left hp] at h
        have hd : d = c := Option.some.inj h
        subst p
        subst d
        exact Or.inl rfl
      · change (if p = w then some d else omegaFirstChildLabel w F) = some c at h
        rw [ite_eq_right hp] at h
        exact Or.inr (ih h)

theorem omegaFirstChildLabel_none_avoids (w : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (h : omegaFirstChildLabel w F = none) (c : TreeN) :
    ¬ InL (w, c) F := by
  revert h
  induction F with
  | nil =>
      intro _ he
      exact he.elim
  | cons e F ih =>
      intro h
      obtain ⟨p, d⟩ := e
      by_cases hp : p = w
      · change (if p = w then some d else omegaFirstChildLabel w F) = none at h
        rw [ite_eq_left hp] at h
        cases h
      · change (if p = w then some d else omegaFirstChildLabel w F) = none at h
        rw [ite_eq_right hp] at h
        intro he
        cases he with
        | inl he =>
            have hh : w = p := congrArg Prod.fst he
            exact hp hh.symm
        | inr he => exact ih h he

def omegaBranchKey (w x : OmegaNode TreeN.zero) : OmegaBranchKey :=
  if x = w then OmegaBranchKey.center
  else match omegaFirstChildLabel w (omegaComputedPairHullEdges w x) with
    | none => OmegaBranchKey.parent
    | some c => OmegaBranchKey.child c

theorem omegaBranchKey_self (w : OmegaNode TreeN.zero) :
    omegaBranchKey w w = OmegaBranchKey.center := by
  unfold omegaBranchKey
  rw [ite_eq_left rfl]

theorem omegaBranchKey_center_iff (w x : OmegaNode TreeN.zero) :
    omegaBranchKey w x = OmegaBranchKey.center ↔ x = w := by
  by_cases hx : x = w
  · subst x
    exact ⟨fun _ => rfl, fun _ => omegaBranchKey_self w⟩
  · constructor
    · intro h
      unfold omegaBranchKey at h
      rw [ite_eq_right hx] at h
      cases hk : omegaFirstChildLabel w (omegaComputedPairHullEdges w x) with
      | none =>
          simp only [hk] at h
          cases h
      | some d =>
          simp only [hk] at h
          cases h
    · intro h
      exact (hx h).elim

theorem omegaBranchKey_child_edge (w x : OmegaNode TreeN.zero) (c : TreeN)
    (h : omegaBranchKey w x = OmegaBranchKey.child c) :
    InL (w, c) (omegaComputedPairHullEdges w x) := by
  unfold omegaBranchKey at h
  by_cases hx : x = w
  · rw [ite_eq_left hx] at h
    cases h
  · rw [ite_eq_right hx] at h
    cases hk : omegaFirstChildLabel w (omegaComputedPairHullEdges w x) with
    | none =>
        simp only [hk] at h
        cases h
    | some d =>
        simp only [hk] at h
        cases h
        exact omegaFirstChildLabel_some_mem w (omegaComputedPairHullEdges w x) c hk

theorem omegaBranchKey_parent_avoids_child_edges
    (w x : OmegaNode TreeN.zero) (h : omegaBranchKey w x = OmegaBranchKey.parent)
    (c : TreeN) : ¬ InL (w, c) (omegaComputedPairHullEdges w x) := by
  unfold omegaBranchKey at h
  by_cases hx : x = w
  · rw [ite_eq_left hx] at h
    cases h
  · rw [ite_eq_right hx] at h
    cases hk : omegaFirstChildLabel w (omegaComputedPairHullEdges w x) with
    | none => exact omegaFirstChildLabel_none_avoids w (omegaComputedPairHullEdges w x) hk c
    | some d =>
        simp only [hk] at h
        cases h

theorem omegaPairHull_child_edge_iff_cone
    (w x : OmegaNode TreeN.zero) (c : TreeN) :
    InL (w, c) (omegaComputedPairHullEdges w x) ↔
      OmegaInCone TreeN.zero (omegaStep TreeN.zero w c) x := by
  rw [omegaComputedPairHullEdges_mem_iff]
  constructor
  · intro h
    cases h with
    | inl h => exact h.2
    | inr h => exact (omega_not_inCone_child_parent TreeN.zero w c h.1).elim
  · intro h
    exact Or.inl ⟨omega_not_inCone_child_parent TreeN.zero w c, h⟩

theorem omegaFirstChildLabel_of_child_cone
    (w x : OmegaNode TreeN.zero) (c : TreeN)
    (hx : OmegaInCone TreeN.zero (omegaStep TreeN.zero w c) x) :
    omegaFirstChildLabel w (omegaComputedPairHullEdges w x) = some c := by
  have hc : InL (w, c) (omegaComputedPairHullEdges w x) :=
    (omegaPairHull_child_edge_iff_cone w x c).mpr hx
  cases hk : omegaFirstChildLabel w (omegaComputedPairHullEdges w x) with
  | none =>
      exact (omegaFirstChildLabel_none_avoids w (omegaComputedPairHullEdges w x) hk c hc).elim
  | some d =>
      have hd : InL (w, d) (omegaComputedPairHullEdges w x) :=
        omegaFirstChildLabel_some_mem w (omegaComputedPairHullEdges w x) d hk
      have hdcone : OmegaInCone TreeN.zero (omegaStep TreeN.zero w d) x :=
        (omegaPairHull_child_edge_iff_cone w x d).mp hd
      by_cases hdc : d = c
      · subst d
        rfl
      · exact (omega_distinct_child_cones TreeN.zero w d c hdc x ⟨hdcone, hx⟩).elim

theorem omegaBranchKey_child_iff_cone
    (w x : OmegaNode TreeN.zero) (c : TreeN) :
    omegaBranchKey w x = OmegaBranchKey.child c ↔
      OmegaInCone TreeN.zero (omegaStep TreeN.zero w c) x := by
  constructor
  · intro h
    exact (omegaPairHull_child_edge_iff_cone w x c).mp
      (omegaBranchKey_child_edge w x c h)
  · intro hx
    have hne : x ≠ w := by
      intro h
      subst x
      exact omega_not_inCone_child_parent TreeN.zero w c hx
    unfold omegaBranchKey
    rw [ite_eq_right hne, omegaFirstChildLabel_of_child_cone w x c hx]

theorem omegaBranchKey_parent_iff_no_child_cone
    (w x : OmegaNode TreeN.zero) (hx : x ≠ w) :
    omegaBranchKey w x = OmegaBranchKey.parent ↔
      ∀ c, ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero w c) x := by
  constructor
  · intro h c hc
    exact (omegaBranchKey_parent_avoids_child_edges w x h c)
      ((omegaPairHull_child_edge_iff_cone w x c).mpr hc)
  · intro h
    unfold omegaBranchKey
    rw [ite_eq_right hx]
    cases hk : omegaFirstChildLabel w (omegaComputedPairHullEdges w x) with
    | none => rfl
    | some c =>
        have he := omegaFirstChildLabel_some_mem w (omegaComputedPairHullEdges w x) c hk
        exact (h c ((omegaPairHull_child_edge_iff_cone w x c).mp he)).elim

theorem omegaDescend_eq_or_in_child_cone
    (w : OmegaNode TreeN.zero) (word : Word TreeN) :
    omegaDescend TreeN.zero w word = w ∨
      ∃ c, OmegaInCone TreeN.zero (omegaStep TreeN.zero w c)
        (omegaDescend TreeN.zero w word) := by
  induction word with
  | nil => exact Or.inl rfl
  | cons c word ih =>
      cases ih with
      | inl he =>
          right
          refine ⟨c, ?_⟩
          change OmegaInCone TreeN.zero (omegaStep TreeN.zero w c)
            (omegaStep TreeN.zero (omegaDescend TreeN.zero w word) c)
          rw [he]
          exact ⟨[], rfl⟩
      | inr he =>
          obtain ⟨d, hd⟩ := he
          right
          refine ⟨d, ?_⟩
          exact omega_inCone_step TreeN.zero (omegaStep TreeN.zero w d)
            (omegaDescend TreeN.zero w word) c hd

theorem omegaBranchKey_parent_iff_outside_cone
    (w x : OmegaNode TreeN.zero) :
    omegaBranchKey w x = OmegaBranchKey.parent ↔
      ¬ OmegaInCone TreeN.zero w x := by
  constructor
  · intro h hcone
    have hne : x ≠ w := by
      intro he
      subst x
      rw [omegaBranchKey_self] at h
      cases h
    obtain ⟨word, hw⟩ := hcone
    have hd := omegaDescend_eq_or_in_child_cone w word
    rw [hw] at hd
    cases hd with
    | inl he => exact hne he
    | inr he =>
        obtain ⟨c, hc⟩ := he
        exact ((omegaBranchKey_parent_iff_no_child_cone w x hne).mp h c) hc
  · intro h
    have hne : x ≠ w := by
      intro he
      subst x
      exact h ⟨[], rfl⟩
    apply (omegaBranchKey_parent_iff_no_child_cone w x hne).mpr
    intro c hc
    apply h
    exact omegaConfluentCone_trans w (omegaStep TreeN.zero w c) x
      ⟨[c], rfl⟩ hc

def omegaBranchKeys (w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) : List OmegaBranchKey :=
  FTree.dedupL (mapL (omegaBranchKey w) vs)

theorem omegaBranchKeys_nodup (w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) : NodupL (omegaBranchKeys w vs) := by
  exact FTree.nodup_dedupL _

theorem omegaBranchKeys_mem_iff (w : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (key : OmegaBranchKey) :
    InL key (omegaBranchKeys w vs) ↔
      ∃ x, InL x vs ∧ omegaBranchKey w x = key := by
  unfold omegaBranchKeys
  rw [FTree.mem_dedupL]
  induction vs with
  | nil =>
      constructor
      · intro h
        exact h.elim
      · intro h
        obtain ⟨x, hx, _⟩ := h
        exact hx.elim
  | cons v vs ih =>
      change (key = omegaBranchKey w v ∨ InL key (mapL (omegaBranchKey w) vs)) ↔
        ∃ x, (x = v ∨ InL x vs) ∧ omegaBranchKey w x = key
      constructor
      · intro h
        cases h with
        | inl he => exact ⟨v, Or.inl rfl, he.symm⟩
        | inr he =>
            obtain ⟨x, hx, hk⟩ := ih.mp he
            exact ⟨x, Or.inr hx, hk⟩
      · intro h
        obtain ⟨x, hx, hk⟩ := h
        cases hx with
        | inl he =>
            subst x
            exact Or.inl hk.symm
        | inr he => exact Or.inr (ih.mpr ⟨x, he, hk⟩)

def omegaBranchGroup (w : OmegaNode TreeN.zero) (key : OmegaBranchKey) :
    List (OmegaNode TreeN.zero) → List (OmegaNode TreeN.zero)
  | [] => []
  | x :: xs =>
      if omegaBranchKey w x = key then x :: omegaBranchGroup w key xs
      else omegaBranchGroup w key xs

theorem omegaBranchGroup_mem_iff (w x : OmegaNode TreeN.zero)
    (key : OmegaBranchKey) (vs : List (OmegaNode TreeN.zero)) :
    InL x (omegaBranchGroup w key vs) ↔ InL x vs ∧ omegaBranchKey w x = key := by
  induction vs with
  | nil =>
      constructor
      · intro h
        exact h.elim
      · intro h
        exact h.1.elim
  | cons v vs ih =>
      by_cases hv : omegaBranchKey w v = key
      · rw [omegaBranchGroup, ite_eq_left hv]
        constructor
        · intro h
          cases h with
          | inl he =>
              subst x
              exact ⟨Or.inl rfl, hv⟩
          | inr he =>
              have hh := ih.mp he
              exact ⟨Or.inr hh.1, hh.2⟩
        · intro h
          cases h.1 with
          | inl he => exact Or.inl he
          | inr he => exact Or.inr (ih.mpr ⟨he, h.2⟩)
      · rw [omegaBranchGroup, ite_eq_right hv]
        constructor
        · intro h
          have hh := ih.mp h
          exact ⟨Or.inr hh.1, hh.2⟩
        · intro h
          cases h.1 with
          | inl he =>
              subst x
              exact (hv h.2).elim
          | inr he => exact ih.mpr ⟨he, h.2⟩

theorem omegaBranchGroup_complete (w x : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (hx : InL x vs) :
    InL x (omegaBranchGroup w (omegaBranchKey w x) vs) := by
  exact (omegaBranchGroup_mem_iff w x (omegaBranchKey w x) vs).mpr ⟨hx, rfl⟩

theorem omegaBranchGroup_disjoint (w x : OmegaNode TreeN.zero)
    (key other : OmegaBranchKey) (h : key ≠ other)
    (vs : List (OmegaNode TreeN.zero))
    (hx : InL x (omegaBranchGroup w key vs))
    (hy : InL x (omegaBranchGroup w other vs)) : False := by
  have hk := (omegaBranchGroup_mem_iff w x key vs).mp hx
  have hl := (omegaBranchGroup_mem_iff w x other vs).mp hy
  exact h (hk.2.symm.trans hl.2)

end Rootless
end LocalStar
