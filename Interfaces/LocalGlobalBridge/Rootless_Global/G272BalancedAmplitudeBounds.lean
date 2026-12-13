import Rootless_Global.G270BalancedEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A pointwise bound for the square of each amplitude controls the cost
    of every primitive edge. This is a conditional result: B is supplied,
    not silently chosen by an excluded classical maximum principle. -/
theorem omegaBalancedSide_edge_cost_le_scaled (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar) (B : QStar)
    (hB : ∀ c, amplitude c * amplitude c ≤ B)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeCost TreeN.zero (omegaBalancedSidePotential b z label amplitude) e ≤
      B * omegaEdgeCost TreeN.zero (omegaMatchedSidePotential b z label 𝟙) e := by
  cases e with
  | mk v k =>
    cases v with
    | spine y =>
      unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
      change ((𝟘 : QStar) + -omegaBalancedSidePotential b z label amplitude
        (omegaStep TreeN.zero (OmegaNode.spine y) k)) * _ ≤
        B * (((𝟘 : QStar) + -omegaMatchedSidePotential b z label 𝟙
          (omegaStep TreeN.zero (OmegaNode.spine y) k)) * _)
      rw [omegaBalancedSide_spine_step_zero, omegaMatchedSide_spine_step_zero,
        neg_zero, zero_add, zero_mul, zero_mul, mul_zero]
      exact TOField.le_refl _
    | side y d hd w =>
      unfold omegaEdgeCost
      rw [omegaBalancedSide_edge_factor, mul_mul_mul_comm]
      exact TOField.mul_le_mul_of_nonneg_right
        (LocalStar.mul_self_nonneg
          (omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label 𝟙)
            (OmegaNode.side y d hd w, k)))
        (hB (omegaSectorFirst (k :: w)))

/-- General bounded-amplitude global energy estimate. No balance condition
    is needed for the energy inequality itself. -/
theorem omegaBalancedSide_global_energy_scaled (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (B : QStar)
    (hB : ∀ c, amplitude c * amplitude c ≤ B)
    (hBn : 𝟘 ≤ B) :
    omegaEnergyBound TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (B * omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙) := by
  intro F hF
  have hle : omegaEnergyOn TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude) F ≤
      B * omegaEnergyOn TreeN.zero
        (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙) F := by
    unfold omegaEnergyOn
    have hs := sumL_le (l := F)
      (f := fun e => omegaEdgeCost TreeN.zero
        (omegaBalancedSidePotential (TreeN.succ b) z label amplitude) e)
      (g := fun e => B * omegaEdgeCost TreeN.zero
        (omegaMatchedSidePotential (TreeN.succ b) z label 𝟙) e)
      (fun e _ => omegaBalancedSide_edge_cost_le_scaled _ _ _ amplitude B hB e)
    rw [sumL_mul_left] at hs
    exact hs
  have htotal := omegaMatchedSide_global_energy_bound b z label hl 𝟙 F hF
  exact TOField.le_trans hle (TOField.mul_le_mul_of_nonneg_left hBn htotal)

/-- The same construction is an actual nonconstant, bounded-energy,
    pointwise Kirchhoff solution whenever amplitudes sum to zero and one
    selected amplitude is nonzero. No variational minimality is asserted. -/
theorem omegaBalancedSide_family_harmonic_energy
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (B : QStar)
    (hB : ∀ c, amplitude c * amplitude c ≤ B) (hBn : 𝟘 ≤ B)
    (hbal : FinSum.sumC (TreeN.succ (TreeN.succ b))
      (fun c => amplitude c.idx) = 𝟘)
    (c : Child (TreeN.succ (TreeN.succ b))) (hc : amplitude c.idx ≠ 𝟘) :
    (∃ v w : OmegaNode TreeN.zero,
      omegaBalancedSidePotential (TreeN.succ b) z label amplitude v ≠
        omegaBalancedSidePotential (TreeN.succ b) z label amplitude w) ∧
    omegaEnergyBound TreeN.zero
      (omegaBalancedSidePotential (TreeN.succ b) z label amplitude)
      (B * omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙) ∧
    ∀ v : OmegaNode TreeN.zero,
      (∀ k, ¬ TreeN.PathLT k (TreeN.succ (TreeN.succ b)) →
        omegaBalancedSidePotential (TreeN.succ b) z label amplitude
          (omegaStep TreeN.zero v k) =
        omegaBalancedSidePotential (TreeN.succ b) z label amplitude v) ∧
      omegaBalancedSidePotential (TreeN.succ b) z label amplitude
          (omegaParent TreeN.zero v) +
        FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun d =>
          omegaBalancedSidePotential (TreeN.succ b) z label amplitude
            (omegaStep TreeN.zero v d.idx)) =
        (omegaNoteArity (TreeN.succ b) + 𝟙) *
          omegaBalancedSidePotential (TreeN.succ b) z label amplitude v := by
  refine ⟨⟨_, _, omegaBalancedSidePotential_nontrivial_of_amplitude
      b z label hl amplitude c hc⟩,
    omegaBalancedSide_global_energy_scaled b z label hl amplitude B hB hBn, ?_⟩
  exact omegaBalancedSide_global_kirchhoff (TreeN.succ b) z label amplitude hbal

end Rootless
end LocalStar
