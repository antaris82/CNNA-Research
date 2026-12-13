import Rootless_Global.G268BalancedNontrivial
import Rootless_Global.G269SectorTailBound

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaBalancedSide_factor_side (b : TreeN) (z y : TreeZ) (label d : TreeN)
    (hd : d ≠ TreeN.zero) (amplitude : TreeN → QStar) (w : Word TreeN) :
    omegaBalancedSidePotential b z label amplitude (OmegaNode.side y d hd w) =
      amplitude (omegaSectorFirst w) *
        omegaMatchedSidePotential b z label 𝟙 (OmegaNode.side y d hd w) := by
  change (if y = z ∧ d = label then
      omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
        (amplitude (omegaSectorFirst w)) else 𝟘) =
    amplitude (omegaSectorFirst w) * (if y = z ∧ d = label then
      omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2 𝟙 else 𝟘)
  by_cases h : y = z ∧ d = label
  · rw [ite_eq_left h, ite_eq_left h]
    unfold omegaNoteSectorProfile
    rw [one_mul]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem omegaMatchedSide_spine_step_zero (b : TreeN) (z y : TreeZ) (label k : TreeN) :
    omegaMatchedSidePotential b z label 𝟙 (omegaStep TreeN.zero (OmegaNode.spine y) k) = 𝟘 := by
  by_cases hk : k = TreeN.zero
  · rw [hk]
    change omegaMatchedSidePotential b z label 𝟙
      (if h : TreeN.zero = TreeN.zero then OmegaNode.spine (y + TreeZ.oneZ)
        else OmegaNode.side y TreeN.zero h []) = 𝟘
    rw [dite_eq_left rfl]
    rfl
  · change omegaMatchedSidePotential b z label 𝟙
      (if h : k = TreeN.zero then OmegaNode.spine (y + TreeZ.oneZ)
        else OmegaNode.side y k h []) = 𝟘
    rw [dite_eq_right hk]
    change (if y = z ∧ k = label then
      omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) []).2 𝟙 else 𝟘) = 𝟘
    by_cases h : y = z ∧ k = label
    · rw [ite_eq_left h]
      exact omegaNoteSectorProfile_zero b _
    · rw [ite_eq_right h]

theorem omegaBalancedSide_edge_factor (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar) (y : TreeZ) (d : TreeN) (hd : d ≠ TreeN.zero)
    (w : Word TreeN) (k : TreeN) :
    omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential b z label amplitude)
      (OmegaNode.side y d hd w, k) =
    amplitude (omegaSectorFirst (k :: w)) *
      omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label 𝟙)
        (OmegaNode.side y d hd w, k) := by
  change omegaBalancedSidePotential b z label amplitude (OmegaNode.side y d hd w) +
    -omegaBalancedSidePotential b z label amplitude (OmegaNode.side y d hd (k :: w)) =
    amplitude (omegaSectorFirst (k :: w)) *
      (omegaMatchedSidePotential b z label 𝟙 (OmegaNode.side y d hd w) +
        -omegaMatchedSidePotential b z label 𝟙 (OmegaNode.side y d hd (k :: w)))
  rw [omegaBalancedSide_factor_side, omegaBalancedSide_factor_side, CRing.mul_sub]
  cases w with
  | nil =>
      change amplitude TreeN.zero * omegaMatchedSidePotential b z label 𝟙 (OmegaNode.side y d hd []) +
          -(amplitude k * omegaMatchedSidePotential b z label 𝟙 (OmegaNode.side y d hd [k])) =
        amplitude k * omegaMatchedSidePotential b z label 𝟙 (OmegaNode.side y d hd []) +
          -(amplitude k * omegaMatchedSidePotential b z label 𝟙 (OmegaNode.side y d hd [k]))
      have hz : omegaMatchedSidePotential b z label 𝟙 (OmegaNode.side y d hd []) = 𝟘 := by
        change (if y = z ∧ d = label then omegaNoteSectorProfile b TreeN.zero 𝟙 else 𝟘) = 𝟘
        by_cases h : y = z ∧ d = label
        · rw [ite_eq_left h, omegaNoteSectorProfile_zero]
        · rw [ite_eq_right h]
      rw [hz, mul_zero, mul_zero]
  | cons c w => rfl

theorem omegaSectorDipole_square_le_one (c : TreeN) :
    omegaSectorDipole c * omegaSectorDipole c ≤ (𝟙 : QStar) := by
  by_cases h0 : c = TreeN.zero
  · rw [h0, omegaSectorDipole_zero, one_mul]
    exact TOField.le_refl _
  · by_cases h1 : c = TreeN.succ TreeN.zero
    · unfold omegaSectorDipole
      rw [OmegaModule.deltaN_ne 𝟙 h0, OmegaModule.deltaN_eq 𝟙 h1, zero_add, neg_mul_neg, one_mul]
      exact TOField.le_refl _
    · unfold omegaSectorDipole
      rw [OmegaModule.deltaN_ne 𝟙 h0, OmegaModule.deltaN_ne 𝟙 h1, neg_zero, zero_add, zero_mul]
      exact TOField.zero_le_one

theorem omegaSectorDipole_edge_cost_le (b : TreeN) (z : TreeZ) (label : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeCost TreeN.zero (omegaBalancedSidePotential b z label omegaSectorDipole) e ≤
      omegaEdgeCost TreeN.zero (omegaMatchedSidePotential b z label 𝟙) e := by
  cases e with
  | mk v k =>
    cases v with
    | spine y =>
      unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
      change ((𝟘 : QStar) + -omegaBalancedSidePotential b z label omegaSectorDipole
        (omegaStep TreeN.zero (OmegaNode.spine y) k)) * _ ≤
        ((𝟘 : QStar) + -omegaMatchedSidePotential b z label 𝟙
          (omegaStep TreeN.zero (OmegaNode.spine y) k)) * _
      rw [omegaBalancedSide_spine_step_zero, omegaMatchedSide_spine_step_zero,
        neg_zero, zero_add, zero_mul]
      exact TOField.le_refl _
    | side y d hd w =>
      unfold omegaEdgeCost
      rw [omegaBalancedSide_edge_factor, mul_mul_mul_comm]
      have h := TOField.mul_le_mul_of_nonneg_right
        (LocalStar.mul_self_nonneg (omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label 𝟙)
          (OmegaNode.side y d hd w, k))) (omegaSectorDipole_square_le_one (omegaSectorFirst (k :: w)))
      rw [one_mul] at h
      exact h

theorem omegaSectorDipole_global_energy_bound (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) :
    omegaEnergyBound TreeN.zero (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
      (omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙) := by
  intro F hF
  have hle : omegaEnergyOn TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) F ≤
      omegaEnergyOn TreeN.zero (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙) F := by
    unfold omegaEnergyOn
    apply sumL_le
    intro e _
    exact omegaSectorDipole_edge_cost_le _ _ _ e
  exact TOField.le_trans hle (omegaMatchedSide_global_energy_bound b z label hl 𝟙 F hF)


theorem omegaSectorDipole_global_harmonic_finite_energy (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) :
    (∃ v w : OmegaNode TreeN.zero,
      omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole v ≠
      omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole w) ∧
    omegaEnergyBound TreeN.zero (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
      (omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙) ∧
    ∀ v : OmegaNode TreeN.zero,
      (∀ k, ¬ TreeN.PathLT k (TreeN.succ (TreeN.succ b)) →
        omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole (omegaStep TreeN.zero v k) =
          omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole v) ∧
      omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole (omegaParent TreeN.zero v) +
        FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c =>
          omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole
            (omegaStep TreeN.zero v c.idx)) =
        (omegaNoteArity (TreeN.succ b) + 𝟙) *
          omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole v := by
  refine ⟨omegaSectorDipole_nontrivial b z label hl, omegaSectorDipole_global_energy_bound b z label hl, ?_⟩
  exact (omegaSectorDipole_nonconstant_global_kirchhoff b z label hl).2


theorem omegaSectorDipole_exterior_cost_le (b : TreeN) (z : TreeZ) (label : TreeN)
    (A : List (OmegaOrientedEdge TreeN.zero)) (e : OmegaOrientedEdge TreeN.zero) :
    omegaPrimitiveExteriorCost (omegaBalancedSidePotential b z label omegaSectorDipole) A e ≤
      omegaPrimitiveExteriorCost (omegaMatchedSidePotential b z label 𝟙) A e := by
  unfold omegaPrimitiveExteriorCost
  cases h : memB e A with
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact omegaSectorDipole_edge_cost_le b z label e
  | true =>
      simp only [ite_true]
      exact TOField.le_refl _

theorem omegaSectorDipole_tail_modulus (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) :
    OmegaPrimitiveCutTailMod (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)))
      (omegaMatchedSideTailModulus b z label hl 𝟙) := by
  intro k F hF
  have hle : sumL F (omegaPrimitiveExteriorCost
      (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b))
        (omegaMatchedSideTailModulus b z label hl 𝟙 k))) ≤
      sumL F (omegaPrimitiveExteriorCost (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙)
        (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b))
          (omegaMatchedSideTailModulus b z label hl 𝟙 k))) := by
    apply sumL_le
    intro e _
    exact omegaSectorDipole_exterior_cost_le _ _ _ _ e
  exact TOField.le_trans hle (omegaMatchedSide_tail_modulus b z label hl 𝟙 k F hF)

theorem omegaSectorDipole_strong_free_response_approximation
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (anchor : OmegaNode TreeN.zero) (k n : TreeN)
    (hn : TreeN.PathLE (omegaMatchedSideTailModulus b z label hl 𝟙 k) n) :
    ∃ vs E, InL anchor vs ∧
      OmegaFiniteFreeResponse vs
        (omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
          (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole))
        (omegaFiniteCutTruncation anchor
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
          (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)) E ∧
      omegaEnergyBound TreeN.zero
        (fun v => omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole v +
          -omegaFiniteCutTruncation anchor
            (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n)
            (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) v)
        (eps (K := QStar) k) := by
  apply omegaCutTailMod_freeResponse_strong_approximation anchor _ _
    (omegaSectorEdgeCut_nodup _ _ _) (omegaSectorEdgeCut_nested _ _ _)
    (omegaMatchedSideTailModulus b z label hl 𝟙)
    (omegaSectorDipole_tail_modulus b z label hl) k n hn

end Rootless
end LocalStar
