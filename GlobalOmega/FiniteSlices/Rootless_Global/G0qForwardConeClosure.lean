import Rootless_Global.G0pFiniteForwardReach

namespace LocalStar
namespace Rootless

variable {b : TreeN}

theorem finiteForwardReach_least_closed (axis : Child b)
    (P : OmegaNode axis.idx → Prop)
    (horigin : P (OmegaNode.spine TreeZ.zeroZ))
    (hstep : ∀ v : OmegaNode axis.idx, P v →
        ∀ c : Child b, P (omegaStep axis.idx v c.idx))
    (v : OmegaNode axis.idx) (hv : FiniteForwardReach axis v) : P v := by
    induction hv with
    | origin =>
        exact horigin
    | next u hu c ih =>
        exact hstep u ih c

theorem finiteForwardReach_parent_or_origin (axis : Child b)
    (v : OmegaNode axis.idx) (hv : FiniteForwardReach axis v) :
    v = OmegaNode.spine TreeZ.zeroZ ∨
        FiniteForwardReach axis (omegaParent axis.idx v) := by
    cases hv with
    | origin =>
        exact Or.inl rfl
    | next u hu c =>
        right
        rw [omegaParent_step]
        exact hu

theorem finiteForwardReach_parent_of_ne_origin (axis : Child b)
    (v : OmegaNode axis.idx) (hv : FiniteForwardReach axis v)
    (hne : v ≠ OmegaNode.spine TreeZ.zeroZ) :
    FiniteForwardReach axis (omegaParent axis.idx v) := by
    cases finiteForwardReach_parent_or_origin axis v hv with
    | inl h =>
        exact (hne h).elim
    | inr h =>
        exact h

end Rootless
end LocalStar
