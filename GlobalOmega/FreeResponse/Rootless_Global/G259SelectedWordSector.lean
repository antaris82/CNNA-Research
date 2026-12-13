import Rootless_F0_A0.PrimitiveOmegaCore
import TreeFoundation.ArityEmbeddings

namespace LocalStar
namespace Rootless

 theorem omegaDescend_word_injective (axis : TreeN) (root : OmegaNode axis) :
    ∀ u v : Word TreeN, omegaDescend axis root u = omegaDescend axis root v → u = v := by
  intro u
  induction u with
  | nil =>
      intro v h
      cases v with
      | nil => rfl
      | cons d t =>
          have hc : omegaDescend axis root (d :: t) = root := h.symm
          have he := omega_no_forward_cycle axis root (d :: t) hc
          cases he
  | cons c u ih =>
      intro v h
      cases v with
      | nil =>
          have hc : omegaDescend axis root (c :: u) = root := h
          have he := omega_no_forward_cycle axis root (c :: u) hc
          cases he
      | cons d t =>
          have hp : omegaDescend axis root u = omegaDescend axis root t ∧ c = d :=
            omega_child_edge_unique axis h
          have ht : u = t := ih t hp.1
          cases ht
          cases hp.2
          rfl

def omegaSelectedWordNode (axis : TreeN) (root : OmegaNode axis) {b : TreeN}
    (w : Word (Child b)) : OmegaNode axis :=
  omegaDescend axis root (ArityEmbedding.wordOmega w)

theorem omegaSelectedWordNode_nil (axis : TreeN) (root : OmegaNode axis) (b : TreeN) :
    omegaSelectedWordNode axis root ([] : Word (Child b)) = root := rfl

theorem omegaSelectedWordNode_cons (axis : TreeN) (root : OmegaNode axis) {b : TreeN}
    (c : Child b) (w : Word (Child b)) :
    omegaSelectedWordNode axis root (c :: w) =
      omegaStep axis (omegaSelectedWordNode axis root w) c.idx := rfl

theorem omegaSelectedWordNode_injective (axis : TreeN) (root : OmegaNode axis) {b : TreeN}
    (u v : Word (Child b))
    (h : omegaSelectedWordNode axis root u = omegaSelectedWordNode axis root v) : u = v := by
  apply ArityEmbedding.wordOmega_injective
  exact omegaDescend_word_injective axis root _ _ h

inductive OmegaSelectedWordReach (axis : TreeN) (root : OmegaNode axis) (b : TreeN) :
    OmegaNode axis → Prop where
  | origin : OmegaSelectedWordReach axis root b root
  | next (v : OmegaNode axis) (h : OmegaSelectedWordReach axis root b v)
      (c : Child b) : OmegaSelectedWordReach axis root b (omegaStep axis v c.idx)

theorem omegaSelectedWordReach_iff_image (axis : TreeN) (root : OmegaNode axis) (b : TreeN)
    (v : OmegaNode axis) :
    OmegaSelectedWordReach axis root b v ↔
      ∃ w : Word (Child b), omegaSelectedWordNode axis root w = v := by
  constructor
  · intro hv
    induction hv with
    | origin => exact ⟨[], rfl⟩
    | next v hv c ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨c :: w, ?_⟩
      rw [omegaSelectedWordNode_cons, hw]
  · intro h
    obtain ⟨w, rfl⟩ := h
    induction w with
    | nil => exact OmegaSelectedWordReach.origin
    | cons c w ih =>
      rw [omegaSelectedWordNode_cons]
      exact OmegaSelectedWordReach.next _ ih c


theorem omegaSelectedWordReach_step_iff (axis : TreeN) (root : OmegaNode axis) (b : TreeN)
    (v : OmegaNode axis) (hv : OmegaSelectedWordReach axis root b v) (k : TreeN) :
    OmegaSelectedWordReach axis root b (omegaStep axis v k) ↔ TreeN.PathLT k b := by
  constructor
  · intro hstep
    obtain ⟨u, hu⟩ := (omegaSelectedWordReach_iff_image axis root b v).mp hv
    obtain ⟨w, hw⟩ := (omegaSelectedWordReach_iff_image axis root b _).mp hstep
    cases w with
    | nil =>
      have hf : omegaDescend axis root (k :: ArityEmbedding.wordOmega u) = root := by
        change omegaStep axis (omegaSelectedWordNode axis root u) k = root
        rw [hu]
        exact hw.symm
      have he := omega_no_forward_cycle axis root _ hf
      cases he
    | cons c w =>
      rw [omegaSelectedWordNode_cons] at hw
      have hc := (omega_child_edge_unique axis hw).2
      rw [← hc]
      exact c.lt
  · intro hk
    exact OmegaSelectedWordReach.next v hv ⟨k, hk⟩

end Rootless
end LocalStar
