import Rootless_Global.G348SelectedFiniteInterpolation

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSelectedDescendant_mono_labels
    (root : OmegaNode TreeN.zero) (A B : List TreeN)
    (hAB : ∀ c, InL c A → InL c B)
    (v : OmegaNode TreeN.zero) (h : OmegaSelectedDescendant root A v) :
    OmegaSelectedDescendant root B v := by
  induction h with
  | origin => exact OmegaSelectedDescendant.origin
  | child hv c hc ih => exact OmegaSelectedDescendant.child ih c (hAB c hc)

theorem omegaSelectedForwardRay_mono_labels
    (root : OmegaNode TreeN.zero) (A B : List TreeN)
    (hAB : ∀ c, InL c A → InL c B)
    (ρ : OmegaForwardRay TreeN.zero) (h : OmegaSelectedForwardRay root A ρ) :
    OmegaSelectedForwardRay root B ρ := by
  exact ⟨h.1, fun n => hAB (ρ.labels n) (h.2 n)⟩

theorem omegaSelectedChildIndices_step_subset (b : TreeN) (c : TreeN)
    (hc : InL c (omegaSelectedChildIndices b)) :
    InL c (omegaSelectedChildIndices (TreeN.succ b)) := by
  unfold omegaSelectedChildIndices at hc ⊢
  obtain ⟨x, _, hx⟩ := inL_mapL_inv hc
  have hlt : TreeN.PathLT x.idx (TreeN.succ (TreeN.succ b)) :=
    TreeN.lt_trans x.lt (TreeN.lt_succ_self (TreeN.succ b))
  have hm := Child.mem_enum (TreeN.succ (TreeN.succ b)) ⟨x.idx, hlt⟩
  have he := inL_mapL Child.idx hm
  rw [hx]
  exact he

theorem omegaSelectedChildIndices_step_new (b : TreeN) :
    InL (TreeN.succ b) (omegaSelectedChildIndices (TreeN.succ b)) ∧
      ¬ InL (TreeN.succ b) (omegaSelectedChildIndices b) := by
  constructor
  · unfold omegaSelectedChildIndices
    have hm := Child.mem_enum (TreeN.succ (TreeN.succ b))
      ⟨TreeN.succ b, TreeN.lt_succ_self (TreeN.succ b)⟩
    exact inL_mapL Child.idx hm
  · intro hc
    unfold omegaSelectedChildIndices at hc
    obtain ⟨x, _, hx⟩ := inL_mapL_inv hc
    have hlt := x.lt
    rw [← hx] at hlt
    exact TreeN.lt_irrefl _ hlt

theorem omegaSelectedDescendant_sector_step
    (root : OmegaNode TreeN.zero) (b : TreeN) (v : OmegaNode TreeN.zero)
    (h : OmegaSelectedDescendant root (omegaSelectedChildIndices b) v) :
    OmegaSelectedDescendant root (omegaSelectedChildIndices (TreeN.succ b)) v :=
  omegaSelectedDescendant_mono_labels root _ _
    (omegaSelectedChildIndices_step_subset b) v h

theorem omegaLargerSectorMove_not_smallerSideConstant
    (root : OmegaNode TreeN.zero) (A B : List TreeN) (hB : NodupL B)
    (d : TreeN) (hdB : InL d B) (hdA : ¬ InL d A) :
    ¬ OmegaSelectedSideConstant root A (omegaCoMovingPotential root B 𝟙) := by
  intro h
  have hv := h root OmegaSelectedDescendant.origin d hdA
    (omegaStep TreeN.zero root d) ⟨[], rfl⟩
  rw [omegaCoMovingPotential_selectedChild_zero root B hB 𝟙 d hdB,
    omegaCoMovingPotential_center_value] at hv
  exact TOField.ne_of_lt (zero_lt_one : (𝟘 : QStar) < 𝟙) hv

theorem omegaSectorStepMove_not_previousSideConstant
    (root : OmegaNode TreeN.zero) (b : TreeN) :
    ¬ OmegaSelectedSideConstant root (omegaSelectedChildIndices b)
      (omegaCoMovingPotential root (omegaSelectedChildIndices (TreeN.succ b)) 𝟙) := by
  obtain ⟨hin, hout⟩ := omegaSelectedChildIndices_step_new b
  exact omegaLargerSectorMove_not_smallerSideConstant root _ _
    (omegaSelectedChildIndices_nodup (TreeN.succ b)) (TreeN.succ b) hin hout

theorem omegaSectorStepMove_not_previousFiniteSpan
    (root : OmegaNode TreeN.zero) (b : TreeN) :
    ¬ (∃ moves : List OmegaCoMovingMove,
      (∀ m, InL m moves →
        OmegaSelectedDescendant root (omegaSelectedChildIndices b) m.vertex ∧
        m.children = omegaSelectedChildIndices b) ∧
      omegaCoMovingPotential root (omegaSelectedChildIndices (TreeN.succ b)) 𝟙 =
        omegaFiniteCoMovingPotential moves) := by
  intro h
  have hi := (omegaFiniteCoMoving_intrinsic_iff root (omegaSelectedChildIndices b)
    (omegaSelectedChildIndices_nodup b)
    (omegaCoMovingPotential root (omegaSelectedChildIndices (TreeN.succ b)) 𝟙)).mp h
  exact omegaSectorStepMove_not_previousSideConstant root b hi.2.1

theorem omegaLargerSectorMove_singleEdgeGap
    (root : OmegaNode TreeN.zero) (A B : List TreeN) (hB : NodupL B)
    (d : TreeN) (hdB : InL d B) (hdA : ¬ InL d A) :
    omegaEnergyOn TreeN.zero
      (fun v => omegaCoMovingPotential root B 𝟙 v +
        -omegaCoMovingPotential root A 𝟙 v) [(root, d)] = 𝟙 := by
  have hSide := omegaCoMoving_sideConstant root A root OmegaSelectedDescendant.origin 𝟙
    root OmegaSelectedDescendant.origin d hdA (omegaStep TreeN.zero root d) ⟨[], rfl⟩
  rw [omegaCoMovingPotential_center_value] at hSide
  have hd : omegaEdgeDrop TreeN.zero
      (fun v => omegaCoMovingPotential root B 𝟙 v + -omegaCoMovingPotential root A 𝟙 v)
      (root, d) = 𝟙 := by
    change ((omegaCoMovingPotential root B 𝟙 root + -omegaCoMovingPotential root A 𝟙 root) +
    -(omegaCoMovingPotential root B 𝟙 (omegaStep TreeN.zero root d) +
      -omegaCoMovingPotential root A 𝟙 (omegaStep TreeN.zero root d))) = 𝟙
    rw [omegaCoMovingPotential_center_value, omegaCoMovingPotential_center_value,
      omegaCoMovingPotential_selectedChild_zero root B hB 𝟙 d hdB, hSide,
      add_neg_cancel, zero_add, zero_add, neg_neg]
  rw [omegaEnergyOn_singleton]
  change omegaEdgeDrop TreeN.zero _ _ * omegaEdgeDrop TreeN.zero _ _ = 𝟙
  rw [hd, one_mul]

theorem omegaSectorStepMove_singleEdgeGap (root : OmegaNode TreeN.zero) (b : TreeN) :
    omegaEnergyOn TreeN.zero
      (fun v => omegaCoMovingPotential root (omegaSelectedChildIndices (TreeN.succ b)) 𝟙 v +
        -omegaCoMovingPotential root (omegaSelectedChildIndices b) 𝟙 v)
      [(root, TreeN.succ b)] = 𝟙 := by
  obtain ⟨hin, hout⟩ := omegaSelectedChildIndices_step_new b
  exact omegaLargerSectorMove_singleEdgeGap root _ _
    (omegaSelectedChildIndices_nodup (TreeN.succ b)) (TreeN.succ b) hin hout

theorem omegaLargerSectorMove_singleEdgeGap_general
    (root : OmegaNode TreeN.zero) (A B : List TreeN) (hB : NodupL B)
    (d : TreeN) (hdB : InL d B) (hdA : ¬ InL d A) (t : QStar) :
    omegaEnergyOn TreeN.zero
      (fun v => omegaCoMovingPotential root B t v +
        -omegaCoMovingPotential root A t v) [(root, d)] = t * t := by
  have hSide := omegaCoMoving_sideConstant root A root OmegaSelectedDescendant.origin t
    root OmegaSelectedDescendant.origin d hdA (omegaStep TreeN.zero root d) ⟨[], rfl⟩
  rw [omegaCoMovingPotential_center_value] at hSide
  have hd : omegaEdgeDrop TreeN.zero
      (fun v => omegaCoMovingPotential root B t v + -omegaCoMovingPotential root A t v)
      (root, d) = t := by
    change ((omegaCoMovingPotential root B t root + -omegaCoMovingPotential root A t root) +
      -(omegaCoMovingPotential root B t (omegaStep TreeN.zero root d) +
        -omegaCoMovingPotential root A t (omegaStep TreeN.zero root d))) = t
    rw [omegaCoMovingPotential_center_value, omegaCoMovingPotential_center_value,
      omegaCoMovingPotential_selectedChild_zero root B hB t d hdB, hSide,
      add_neg_cancel, zero_add, zero_add, neg_neg]
  rw [omegaEnergyOn_singleton]
  change omegaEdgeDrop TreeN.zero _ _ * omegaEdgeDrop TreeN.zero _ _ = t * t
  rw [hd]

end Rootless
end LocalStar
