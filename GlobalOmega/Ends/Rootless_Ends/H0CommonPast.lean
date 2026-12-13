import Rootless_F0_A0.PrimitiveOmegaCore

namespace LocalStar
namespace Rootless

def OmegaSharedPast (u v : OmegaNode TreeN.zero) : Prop :=
  ∃ a : OmegaNode TreeN.zero,
    OmegaInCone TreeN.zero a u ∧ OmegaInCone TreeN.zero a v

theorem omega_shared_past (u v : OmegaNode TreeN.zero) :
    OmegaSharedPast u v := by
  obtain ⟨z, hz⟩ := omega_finite_common_ancestor [u, v]
  exact ⟨OmegaNode.spine z, hz u (Or.inl rfl),
    hz v (Or.inr (Or.inl rfl))⟩

theorem omega_step_ne_self (axis : TreeN) (v : OmegaNode axis)
    (c : TreeN) : omegaStep axis v c ≠ v := by
  intro h
  have hc : omegaDescend axis v ([c] : Word TreeN) = v := h
  have hf := omega_no_forward_cycle axis v [c] hc
  cases hf

theorem omega_parent_ne_self (axis : TreeN) (v : OmegaNode axis) :
    omegaParent axis v ≠ v := by
  intro h
  have hs := omegaStep_parent axis v
  rw [h] at hs
  exact omega_step_ne_self axis v (omegaIncoming axis v) hs

theorem omega_no_root_vertex (axis : TreeN) (v : OmegaNode axis) :
    ∃ p : OmegaNode axis,
      p ≠ v ∧
      omegaStep axis p (omegaIncoming axis v) = v := by
  exact ⟨omegaParent axis v, omega_parent_ne_self axis v,
    omegaStep_parent axis v⟩

theorem omega_children_label_injective (axis : TreeN)
    (v : OmegaNode axis) {c d : TreeN}
    (h : omegaStep axis v c = omegaStep axis v d) : c = d := by
  calc
    c = omegaIncoming axis (omegaStep axis v c) :=
      (omegaIncoming_step axis v c).symm
    _ = omegaIncoming axis (omegaStep axis v d) := congrArg (omegaIncoming axis) h
    _ = d := omegaIncoming_step axis v d

end Rootless
end LocalStar

