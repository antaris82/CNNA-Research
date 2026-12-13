import Rootless_Global.G582OmegaShellSpinBridge
import Rootless_Global.G0aFiniteFluxGate

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

def r162OmegaShellNode {b : TreeN} (v : OmegaNode TreeN.zero) : Option (Child b) → OmegaNode TreeN.zero
  | none => omegaParent TreeN.zero v
  | some c => omegaStep TreeN.zero v c.idx

theorem r162OmegaShellNode_injective {b : TreeN} (v : OmegaNode TreeN.zero)
    (x y : Option (Child b)) (h : r162OmegaShellNode v x = r162OmegaShellNode v y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some d => exact (r161Parent_ne_child v d.idx h).elim
  | some c =>
    cases y with
    | none => exact (r161Parent_ne_child v c.idx h.symm).elim
    | some d =>
      have hi := (omega_child_edge_unique TreeN.zero h).2
      exact congrArg some (Child.ext hi)

theorem r162OmegaShell_distance_two {b : TreeN} (v : OmegaNode TreeN.zero)
    (x y : Option (Child b)) (hxy : x ≠ y) :
    omegaComputedDistance (r162OmegaShellNode v x) (r162OmegaShellNode v y) = TreeN.succ TreeN.one := by
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some d => exact r161ParentChild_distance v d.idx
  | some c =>
    cases y with
    | none =>
      rw [omegaComputedDistance_symmetric]
      exact r161ParentChild_distance v c.idx
    | some d =>
      apply r161Sibling_distance
      intro hi
      exact hxy (congrArg some (Child.ext hi))

theorem r162OmegaShell_relabel_isometry {b : TreeN} (v : OmegaNode TreeN.zero)
    (f : Option (Child b) → Option (Child b))
    (hf : ∀ x y, f x = f y → x = y) (x y : Option (Child b)) :
    omegaComputedDistance (r162OmegaShellNode v (f x)) (r162OmegaShellNode v (f y)) =
      omegaComputedDistance (r162OmegaShellNode v x) (r162OmegaShellNode v y) := by
  letI : DecidableEq (Option (Child b)) := inferInstance
  by_cases he : x = y
  · rw [he,omegaComputedDistance_self_zero,omegaComputedDistance_self_zero]
  · rw [r162OmegaShell_distance_two v (f x) (f y) (fun h => he (hf x y h)),
      r162OmegaShell_distance_two v x y he]

theorem r162OmegaShell_cyclic_isometry (v : OmegaNode TreeN.zero) (x y : Shell.L5) :
    omegaComputedDistance (r162OmegaShellNode v (Shell.cyc5 x)) (r162OmegaShellNode v (Shell.cyc5 y)) =
      omegaComputedDistance (r162OmegaShellNode v x) (r162OmegaShellNode v y) :=
  r162OmegaShell_relabel_isometry v Shell.cyc5 (fun _ _ h => Shell.cyc5_injective h) x y

theorem r162OmegaShell_cyclic_no_parent_extension (v : OmegaNode TreeN.zero)
    (F : OmegaNode TreeN.zero → OmegaNode TreeN.zero)
    (hcenter : F v = v)
    (hparent : ∀ w, F (omegaParent TreeN.zero w) = omegaParent TreeN.zero (F w)) :
    ¬ (∀ x : Shell.L5, F (r162OmegaShellNode v x) = r162OmegaShellNode v (Shell.cyc5 x)) := by
  intro h
  have he := h none
  exact r161ParentPreserving_no_shell_swap v q1.idx F hcenter hparent he

theorem r162OmegaShell_never_exhausts_children {b : TreeN} (v : OmegaNode TreeN.zero) :
    ∃ c : TreeN, ∀ x : Option (Child b), omegaStep TreeN.zero v c ≠ r162OmegaShellNode v x := by
  let L := omegaParent TreeN.zero v :: mapL (fun d : Child b => omegaStep TreeN.zero v d.idx) (Child.enum b)
  obtain ⟨c,hc⟩ := omega_child_outside_finite TreeN.zero v L
  refine ⟨c,?_⟩
  intro x he
  apply hc
  rw [he]
  cases x with
  | none => exact Or.inl rfl
  | some d => exact Or.inr (inL_mapL (fun e : Child b => omegaStep TreeN.zero v e.idx) (Child.mem_enum b d))

end Rootless
end LocalStar
