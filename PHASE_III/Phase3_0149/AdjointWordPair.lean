import Phase3_0149.ComplementWordResponse

open ListOps

namespace LocalStar.Rootless

def p3awPut {α : Type} (c : α) (w : Word α) : Word α := w ++ [c]

def p3awTake {α : Type} [DecidableEq α] (c : α) (w : Word α) : Option (Word α) :=
  match w.reverse with
  | [] => none
  | d::v => if d = c then some v.reverse else none

theorem p3aw_take_put_same {α : Type} [DecidableEq α] (c : α) (w : Word α) :
    p3awTake c (p3awPut c w) = some w := by
  unfold p3awTake p3awPut
  rw [List.reverse_append]
  change (if c = c then some w.reverse.reverse else none) = some w
  rw [ite_eq_left rfl,List.reverse_reverse]

theorem p3aw_take_put_other {α : Type} [DecidableEq α] (c d : α) (w : Word α) (h : d ≠ c) :
    p3awTake c (p3awPut d w) = none := by
  unfold p3awTake p3awPut
  rw [List.reverse_append]
  change (if d = c then some w.reverse.reverse else none) = none
  rw [ite_eq_right h]

theorem p3aw_take_exact {α : Type} [DecidableEq α] (c : α) (v w : Word α) :
    p3awTake c v = some w ↔ v = p3awPut c w := by
  constructor
  · intro h
    unfold p3awTake at h
    cases hv : v.reverse with
    | nil => rw [hv] at h; cases h
    | cons d t =>
      rw [hv] at h
      change (if d = c then some t.reverse else none) = some w at h
      by_cases he : d = c
      · rw [ite_eq_left he] at h
        have ht := Option.some.inj h
        have hv' := congrArg List.reverse hv
        rw [List.reverse_reverse,List.reverse_cons,ht,he] at hv'
        exact hv'
      · rw [ite_eq_right he] at h
        cases h
  · intro h
    rw [h,p3aw_take_put_same]

theorem p3aw_common_word_kernel {α : Type} [DecidableEq α] (w : Word α) :
    (∀ c : α, p3awTake c w = none) ↔ w = [] := by
  constructor
  · intro h
    cases he : w.reverse with
    | nil =>
      have hr := congrArg List.reverse he
      rw [List.reverse_reverse] at hr
      exact hr
    | cons c t =>
      have hw : w = p3awPut c t.reverse := by
        have hr := congrArg List.reverse he
        rw [List.reverse_reverse,List.reverse_cons] at hr
        exact hr
      have hh := h c
      rw [hw,p3aw_take_put_same] at hh
      cases hh
  · rintro rfl c
    rfl

theorem p3aw_word_child_cone (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (w : R248Word b) :
    p3wlEndpoint o (p3awPut c w) =
      p3wlEndpoint (omegaStep TreeN.zero o c.idx) w :=
  p3wl_endpoint_append o w [c]

theorem p3aw_relative_complement_word (o : OmegaNode TreeN.zero) (b : TreeN)
    (c : Child (r248Arity b)) (w : R248Word b) :
    p3awTake c w = none ↔
      ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero o c.idx) (p3wlEndpoint o w) := by
  constructor
  · intro h hc
    obtain ⟨v,hv⟩ :=
      (omegaSelectedCone_iff_suffix TreeN.zero o ([c] : R248Word b) w).mp hc
    rw [p3wl_appL_eq_append] at hv
    have hh := (p3aw_take_exact c w v).mpr hv
    rw [h] at hh
    cases hh
  · intro h
    cases ht : p3awTake c w with
    | none => rfl
    | some v =>
      have he := (p3aw_take_exact c w v).mp ht
      apply False.elim
      apply h
      rw [he,p3aw_word_child_cone]
      exact ⟨ArityEmbedding.wordOmega v,rfl⟩

theorem p3aw_every_node_both_roles (v : OmegaNode TreeN.zero) :
    (∃ w, omegaParent TreeN.zero w = v ∧ w ≠ v) ∧
    (∃ u c, omegaStep TreeN.zero u c = v ∧ u ≠ v) := by
  constructor
  · refine ⟨omegaStep TreeN.zero v TreeN.zero,omegaParent_step _ _ _,?_⟩
    intro he
    have h := omega_no_forward_cycle TreeN.zero v [TreeN.zero] he
    cases h
  · refine ⟨omegaParent TreeN.zero v,omegaIncoming TreeN.zero v,omegaStep_parent _ _,?_⟩
    intro he
    have h := omegaStep_parent TreeN.zero v
    rw [he] at h
    have hh := omega_no_forward_cycle TreeN.zero v [omegaIncoming TreeN.zero v] h
    cases hh

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3aw_take_put_same
#print axioms LocalStar.Rootless.p3aw_take_put_other
#print axioms LocalStar.Rootless.p3aw_take_exact
#print axioms LocalStar.Rootless.p3aw_common_word_kernel
#print axioms LocalStar.Rootless.p3aw_word_child_cone
#print axioms LocalStar.Rootless.p3aw_relative_complement_word
#print axioms LocalStar.Rootless.p3aw_every_node_both_roles
