import Rootless_Ends.H1e5dBackwardForwardSeparation

namespace LocalStar
namespace Rootless

def OmegaPrimitiveAdjacent (axis : TreeN)
    (u v : OmegaNode axis) : Prop :=
  omegaParent axis u = v ∨ omegaParent axis v = u

theorem omegaPrimitiveAdjacent_symm (axis : TreeN)
    (u v : OmegaNode axis) :
    OmegaPrimitiveAdjacent axis u v ↔ OmegaPrimitiveAdjacent axis v u := by
  constructor
  · intro h
    cases h with
    | inl h => exact Or.inr h
    | inr h => exact Or.inl h
  · intro h
    cases h with
    | inl h => exact Or.inr h
    | inr h => exact Or.inl h

theorem omegaPrimitiveAdjacent_step (axis : TreeN)
    (v : OmegaNode axis) (c : TreeN) :
    OmegaPrimitiveAdjacent axis v (omegaStep axis v c) := by
  exact Or.inr (omegaParent_step axis v c)

theorem omegaPrimitiveAdjacent_parent (axis : TreeN)
    (v : OmegaNode axis) :
    OmegaPrimitiveAdjacent axis v (omegaParent axis v) := by
  exact Or.inl rfl

theorem omegaPrimitiveAdjacent_iff_step (axis : TreeN)
    (u v : OmegaNode axis) :
    OmegaPrimitiveAdjacent axis u v ↔
      (∃ c : TreeN, v = omegaStep axis u c) ∨
        (∃ c : TreeN, u = omegaStep axis v c) := by
  constructor
  · intro h
    cases h with
    | inl h =>
        right
        refine ⟨omegaIncoming axis u, ?_⟩
        calc
          u = omegaStep axis (omegaParent axis u) (omegaIncoming axis u) :=
                (omegaStep_parent axis u).symm
          _ = omegaStep axis v (omegaIncoming axis u) := by rw [h]
    | inr h =>
        left
        refine ⟨omegaIncoming axis v, ?_⟩
        calc
          v = omegaStep axis (omegaParent axis v) (omegaIncoming axis v) :=
                (omegaStep_parent axis v).symm
          _ = omegaStep axis u (omegaIncoming axis v) := by rw [h]
  · intro h
    cases h with
    | inl he =>
        right
        obtain ⟨c, hc⟩ := he
        rw [hc]
        exact omegaParent_step axis u c
    | inr he =>
        left
        obtain ⟨c, hc⟩ := he
        rw [hc]
        exact omegaParent_step axis v c

structure OmegaUndirectedSimpleRay (axis : TreeN) : Type where
  vertex : TreeN → OmegaNode axis
  adjacent : ∀ n : TreeN,
    OmegaPrimitiveAdjacent axis (vertex n) (vertex (TreeN.succ n))
  injective : ∀ {m n : TreeN}, vertex m = vertex n → m = n

def omegaUndirectedBackwardRay (axis : TreeN) (v : OmegaNode axis) :
    OmegaUndirectedSimpleRay axis where
  vertex := omegaParentIter axis v
  adjacent := by
    intro n
    exact omegaPrimitiveAdjacent_parent axis (omegaParentIter axis v n)
  injective := by
    intro m n h
    exact omegaParentIter_injective axis v h

def omegaUndirectedForwardRay {axis : TreeN} (x : OmegaForwardRay axis) :
    OmegaUndirectedSimpleRay axis where
  vertex := omegaForwardVertex x
  adjacent := by
    intro n
    exact Or.inr (omegaRayVertex_parent_succ axis x.origin x.labels n)
  injective := by
    intro m n h
    exact omegaForwardVertex_injective x h

theorem omegaTreeN_ne_succ_succ (n : TreeN) :
    n ≠ TreeN.succ (TreeN.succ n) := by
  induction n with
  | nil =>
      intro h
      exact TreeN.succ_ne_zero (TreeN.succ TreeN.zero) h.symm
  | cons c n ih =>
      cases c
      intro h
      exact ih (TreeN.succ_injective h)

theorem omegaUndirectedRay_forward_successor {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) :
    omegaParent axis (r.vertex (TreeN.succ (TreeN.succ n))) =
      r.vertex (TreeN.succ n) := by
  cases r.adjacent (TreeN.succ n) with
  | inl hback =>
      have hsame : r.vertex n = r.vertex (TreeN.succ (TreeN.succ n)) :=
        hforward.symm.trans hback
      exact (omegaTreeN_ne_succ_succ n (r.injective hsame)).elim
  | inr hf => exact hf

theorem omegaUndirectedRay_forward_tail {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis) (n : TreeN)
    (hforward : omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) :
    ∀ k : TreeN,
      omegaParent axis (r.vertex (TreeN.succ (n + k))) =
        r.vertex (n + k) := by
  intro k
  induction k with
  | nil =>
      have hzero : n + TreeN.zero = n := TreeN.add_zero n
      change omegaParent axis (r.vertex (TreeN.succ (n + TreeN.zero))) =
        r.vertex (n + TreeN.zero)
      calc
        omegaParent axis (r.vertex (TreeN.succ (n + TreeN.zero))) =
            omegaParent axis (r.vertex (TreeN.succ n)) :=
              congrArg (fun z : TreeN =>
                omegaParent axis (r.vertex (TreeN.succ z))) hzero
        _ = r.vertex n := hforward
        _ = r.vertex (n + TreeN.zero) :=
              congrArg r.vertex hzero.symm
  | cons c k ih =>
      cases c
      have hstep : n + TreeN.succ k = TreeN.succ (n + k) :=
        TreeN.add_succ n k
      have hs := omegaUndirectedRay_forward_successor r (n + k) ih
      change omegaParent axis (r.vertex (TreeN.succ (n + TreeN.succ k))) =
        r.vertex (n + TreeN.succ k)
      calc
        omegaParent axis (r.vertex (TreeN.succ (n + TreeN.succ k))) =
            omegaParent axis (r.vertex (TreeN.succ (TreeN.succ (n + k)))) :=
              congrArg (fun z : TreeN =>
                omegaParent axis (r.vertex (TreeN.succ z))) hstep
        _ = r.vertex (TreeN.succ (n + k)) := hs
        _ = r.vertex (n + TreeN.succ k) :=
              congrArg r.vertex hstep.symm

theorem omegaUndirectedRay_backward_of_no_forward {axis : TreeN}
    (r : OmegaUndirectedSimpleRay axis)
    (h : ∀ n : TreeN,
      ¬ omegaParent axis (r.vertex (TreeN.succ n)) = r.vertex n) :
    ∀ n : TreeN,
      omegaParent axis (r.vertex n) = r.vertex (TreeN.succ n) := by
  intro n
  cases r.adjacent n with
  | inl hb => exact hb
  | inr hf => exact (h n hf).elim

end Rootless
end LocalStar

