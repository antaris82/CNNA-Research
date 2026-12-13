import Rootless_Global.G225FullLayerConstantMinimum
import Rootless_Global.G35ConfluentPathNoRepeat
import Rootless_Ends.H1cForwardSeparation
import Rootless_Global.G0uPrimitiveResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFullForwardLayer_one_cut_outside
    (v : OmegaNode TreeN.zero) (c d k : TreeN) :
    ¬ OmegaInCone TreeN.zero
      (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)
      (omegaStep TreeN.zero v k) := by
  intro h
  let w := omegaStep TreeN.zero v c
  let root := omegaStep TreeN.zero w d
  have hparent : ¬ OmegaInCone TreeN.zero root v := by
    intro hv
    have hw : OmegaInCone TreeN.zero root w := omega_inCone_step TreeN.zero root v c hv
    exact omega_not_inCone_child_parent TreeN.zero w d hw
  have hor := omega_inCone_step_back_or_root TreeN.zero root v k h
  cases hor with
  | inl hv => exact hparent hv
  | inr he =>
    have hvw : v = w := (omega_child_edge_unique TreeN.zero he).1
    exact omegaHeight_step_ne TreeN.zero v c (congrArg (omegaHeight TreeN.zero) hvw.symm)

theorem omegaFullForwardLayer_one_nonunique_finiteEnergy
    (v : OmegaNode TreeN.zero) (c d : TreeN) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      omegaEnergyBound TreeN.zero U 𝟙 ∧
      (∀ x, omegaFullForwardLayer v (TreeN.succ TreeN.zero) x → U x = 𝟘) ∧
      U ≠ (fun _ => 𝟘) := by
  let w := omegaStep TreeN.zero v c
  let U := omegaPrimitiveCutPotential w d 𝟘 𝟙
  refine ⟨U, ?_, ?_, ?_⟩
  · have h := omegaPrimitiveCutPotential_energyBound w d (𝟘 : QStar) 𝟙
    change omegaEnergyBound TreeN.zero U ((𝟘 + -𝟙) * (𝟘 + -𝟙)) at h
    rw [zero_add, neg_mul_neg, one_mul] at h
    exact h
  · intro x hx
    obtain ⟨k, hk⟩ := (omegaFullForwardLayer_succ v x TreeN.zero).mp hx
    have hx' : x = omegaStep TreeN.zero v k := hk
    subst x
    apply omegaPrimitiveCutPotential_outside
    exact omegaFullForwardLayer_one_cut_outside v c d k
  · intro h
    have hx := congrFun h (omegaStep TreeN.zero w d)
    change omegaPrimitiveCutPotential w d 𝟘 𝟙 (omegaStep TreeN.zero w d) = 𝟘 at hx
    rw [omegaPrimitiveCutPotential_trace_child] at hx
    exact TField.zero_ne_one hx.symm

theorem omegaFullForwardLayer_inside_cone
    (v x : OmegaNode TreeN.zero) (n : TreeN)
    (h : omegaFullForwardLayer v n x) : OmegaInCone TreeN.zero v x := by
  induction n generalizing v with
  | nil =>
    change x = v at h
    subst x
    exact ⟨[], rfl⟩
  | cons a n ih =>
    cases a
    obtain ⟨k, hk⟩ := (omegaFullForwardLayer_succ v x n).mp h
    exact omegaConfluentCone_trans v (omegaStep TreeN.zero v k) x
      ⟨[k], rfl⟩ (ih (omegaStep TreeN.zero v k) hk)

theorem omegaFullForwardLayer_cut_outside
    (v w x : OmegaNode TreeN.zero) (n : TreeN) (d : TreeN)
    (hw : omegaFullForwardLayer v n w)
    (hx : omegaFullForwardLayer v n x) :
    ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero w d) x := by
  induction n generalizing v with
  | nil =>
    change w = v at hw
    change x = v at hx
    subst w
    subst x
    exact omega_not_inCone_child_parent TreeN.zero v d
  | cons a n ih =>
    cases a
    obtain ⟨k, hk⟩ := (omegaFullForwardLayer_succ v w n).mp hw
    obtain ⟨l, hl⟩ := (omegaFullForwardLayer_succ v x n).mp hx
    by_cases hkl : k = l
    · subst l
      exact ih (omegaStep TreeN.zero v k) hk hl
    · intro hcone
      have hkw := omegaFullForwardLayer_inside_cone (omegaStep TreeN.zero v k) w n hk
      have hcut := omega_inCone_step TreeN.zero (omegaStep TreeN.zero v k) w d hkw
      have hkx := omegaConfluentCone_trans (omegaStep TreeN.zero v k)
        (omegaStep TreeN.zero w d) x hcut hcone
      have hlx := omegaFullForwardLayer_inside_cone (omegaStep TreeN.zero v l) x n hl
      exact omega_distinct_child_cones TreeN.zero v k l hkl x ⟨hkx, hlx⟩

theorem omegaFullForwardLayer_nonunique_finiteEnergy
    (v w : OmegaNode TreeN.zero) (n d : TreeN)
    (hw : omegaFullForwardLayer v n w) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      omegaEnergyBound TreeN.zero U 𝟙 ∧
      (∀ x, omegaFullForwardLayer v n x → U x = 𝟘) ∧
      U ≠ (fun _ => 𝟘) := by
  let U := omegaPrimitiveCutPotential w d 𝟘 𝟙
  refine ⟨U, ?_, ?_, ?_⟩
  · have h := omegaPrimitiveCutPotential_energyBound w d (𝟘 : QStar) 𝟙
    change omegaEnergyBound TreeN.zero U ((𝟘 + -𝟙) * (𝟘 + -𝟙)) at h
    rw [zero_add, neg_mul_neg, one_mul] at h
    exact h
  · intro x hx
    apply omegaPrimitiveCutPotential_outside
    exact omegaFullForwardLayer_cut_outside v w x n d hw hx
  · intro h
    have hx := congrFun h (omegaStep TreeN.zero w d)
    change omegaPrimitiveCutPotential w d 𝟘 𝟙 (omegaStep TreeN.zero w d) = 𝟘 at hx
    rw [omegaPrimitiveCutPotential_trace_child] at hx
    exact TField.zero_ne_one hx.symm

theorem omegaFullForwardLayer_nonempty
    (v : OmegaNode TreeN.zero) (n : TreeN) :
    ∃ w, omegaFullForwardLayer v n w := by
  induction n generalizing v with
  | nil => exact ⟨v, rfl⟩
  | cons a n ih =>
    cases a
    obtain ⟨w, hw⟩ := ih (omegaStep TreeN.zero v TreeN.zero)
    exact ⟨w, (omegaFullForwardLayer_succ v w n).mpr ⟨TreeN.zero, hw⟩⟩

theorem omegaFullForwardLayer_nonunique_all_depths
    (v : OmegaNode TreeN.zero) (n : TreeN) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      omegaEnergyBound TreeN.zero U 𝟙 ∧
      (∀ x, omegaFullForwardLayer v n x → U x = 𝟘) ∧
      U ≠ (fun _ => 𝟘) := by
  obtain ⟨w, hw⟩ := omegaFullForwardLayer_nonempty v n
  exact omegaFullForwardLayer_nonunique_finiteEnergy v w n TreeN.zero hw

end Rootless
end LocalStar
