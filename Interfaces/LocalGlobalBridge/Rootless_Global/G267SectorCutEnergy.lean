import Rootless_Global.G266PrimitiveSectorLevels
import Rootless_Global.G265SectorShellResistance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaMatchedSide_cut_energy (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaEnergyOn TreeN.zero (omegaMatchedSidePotential b z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n) =
    omegaMatchedSidePartialShellEnergy b z label hl amplitude n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      change omegaEnergyOn TreeN.zero (omegaMatchedSidePotential b z label amplitude)
        (appL (omegaSectorLevelEdges TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n)
          (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n)) =
        omegaMatchedSideShellEnergy b z label hl amplitude n +
          omegaMatchedSidePartialShellEnergy b z label hl amplitude n
      unfold omegaEnergyOn at ih ⊢
      rw [sumL_appL, ← omegaEnergyOn, omegaSectorLevelEdges_energy, ih]

theorem omegaMatchedSide_cut_exact_residual
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude +
      -omegaEnergyOn TreeN.zero (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
        (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n) =
      (omegaNoteArity (TreeN.succ b) * omegaMatchedSideShellEnergy
        (TreeN.succ b) z label hl amplitude TreeN.zero) *
        (omegaNoteDecay (TreeN.succ b) n *
          omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ b)))) := by
  rw [omegaMatchedSide_cut_energy]
  exact omegaMatchedSideShellTotal_branching_residual b z label hl amplitude n


theorem omegaNoteArity_positive (b : TreeN) : 𝟘 < omegaNoteArity b := by
  exact TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ b)

theorem omegaNoteDecay_nonneg (b n : TreeN) : 𝟘 ≤ omegaNoteDecay b n := by
  induction n with
  | nil =>
      change (𝟘 : QStar) ≤ 𝟙
      exact TOField.le_of_lt TOField.zero_lt_one
  | cons c n ih =>
      cases c
      change (𝟘 : QStar) ≤ inv (omegaNoteArity b) * omegaNoteDecay b n
      exact TOField.mul_nonneg (TOField.le_of_lt (TOField.inv_pos (omegaNoteArity_positive b))) ih

theorem omegaNoteBranching_fixedPoint_nonneg (b : TreeN) :
    𝟘 ≤ omegaLayerDerivedFixedPoint (inv (omegaNoteArity (TreeN.succ b))) := by
  have hq : (𝟙 : QStar) ≤ omegaNoteArity (TreeN.succ b) := by
    change (𝟙 : QStar) ≤ 𝟙 + natCast (TreeN.succ b)
    exact TOField.le_add_of_nonneg_right (TOField.natCast_nonneg _)
  have hi : inv (omegaNoteArity (TreeN.succ b)) ≤ (𝟙 : QStar) := by
    have h := TOField.inv_le_inv (K := QStar) TOField.zero_lt_one hq
    rw [TOField.inv_one] at h
    exact h
  have hden_nonneg : (𝟘 : QStar) ≤ 𝟙 + -inv (omegaNoteArity (TreeN.succ b)) :=
    TOField.sub_nonneg_of_le hi
  have hden_pos : (𝟘 : QStar) < 𝟙 + -inv (omegaNoteArity (TreeN.succ b)) :=
    TOField.lt_of_le_of_ne hden_nonneg
      (fun h => omegaNoteArity_branching_den_ne_zero b h.symm)
  unfold omegaLayerDerivedFixedPoint
  exact TOField.mul_nonneg (TOField.le_of_lt (TOField.inv_pos hden_pos))
    (TOField.le_of_lt (TOField.inv_pos (omegaNoteArity_positive (TreeN.succ b))))

theorem omegaMatchedSide_shell_zero_nonneg (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) :
    𝟘 ≤ omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero := by
  rw [← omegaSectorLevelEdges_energy]
  exact omegaEnergyOn_nonneg _ _ _

theorem omegaMatchedSide_cut_le_total (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaEnergyOn TreeN.zero (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
      (omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ (TreeN.succ b)) n) ≤
    omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude := by
  apply TOField.le_of_sub_nonneg
  rw [omegaMatchedSide_cut_exact_residual]
  apply TOField.mul_nonneg
  · exact TOField.mul_nonneg (TOField.le_of_lt (omegaNoteArity_positive _))
      (omegaMatchedSide_shell_zero_nonneg _ _ _ _ _)
  · exact TOField.mul_nonneg (omegaNoteDecay_nonneg _ _) (omegaNoteBranching_fixedPoint_nonneg b)

theorem omegaMatchedSide_global_energy_bound (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) :
    omegaEnergyBound TreeN.zero (omegaMatchedSidePotential (TreeN.succ b) z label amplitude)
      (omegaMatchedSideShellTotal (TreeN.succ b) z label hl amplitude) := by
  intro F hF
  obtain ⟨n, hn⟩ := omegaMatchedSide_finite_sample_energy_bound (TreeN.succ b) z label hl amplitude F hF
  exact TOField.le_trans hn (omegaMatchedSide_cut_le_total b z label hl amplitude n)

end Rootless
end LocalStar
