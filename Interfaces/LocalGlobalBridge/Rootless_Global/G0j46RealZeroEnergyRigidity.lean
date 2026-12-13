import Rootless_Global.G0j45EdgewiseLimitUniqueness
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaRealEdgeCost_nonneg
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    (𝟘 : TreeR QStar) ≤ omegaRealEdgeCost V e := by
  unfold omegaRealEdgeCost
  exact omegaReal_square_nonneg (omegaRealEdgeDrop V e)

theorem omegaRealEnergyOn_singleton
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEnergyOn V [e] = omegaRealEdgeCost V e := by
  unfold omegaRealEnergyOn
  exact SComplex.sumRL_single e (omegaRealEdgeCost V)

theorem omegaReal_square_eq_zero_iff (x : TreeR QStar) :
    x * x = 𝟘 ↔ x = 𝟘 := by
  constructor
  · intro h
    apply TreeR.eq_of_not_not_eq
    intro hn
    exact hn (TreeR.eq_zero_of_mul_eq_zero_of_ne hn h)
  · intro h
    rw [h]
    exact zero_mul _

theorem omegaRealEdgeCost_eq_zero_iff_drop_eq_zero
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost V e = 𝟘 ↔ omegaRealEdgeDrop V e = 𝟘 := by
  unfold omegaRealEdgeCost
  exact omegaReal_square_eq_zero_iff (omegaRealEdgeDrop V e)

def OmegaRealZeroGradient
    (V : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ e : OmegaOrientedEdge TreeN.zero, omegaRealEdgeDrop V e = 𝟘

def OmegaRealZeroEnergy
    (V : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
    omegaRealEnergyOn V F ≤ 𝟘

theorem omegaRealZeroGradient_energyOn
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (h : OmegaRealZeroGradient V)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn V F = 𝟘 := by
  unfold omegaRealEnergyOn
  apply SComplex.sumRL_eq_zero F
  intro e _
  unfold omegaRealEdgeCost
  rw [h e]
  exact zero_mul _

theorem omegaRealZeroEnergy_iff_zeroGradient
    (V : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaRealZeroEnergy V ↔ OmegaRealZeroGradient V := by
  constructor
  · intro h e
    have hsingle : NodupL [e] := ⟨(fun he => he.elim), trivial⟩
    have hle : omegaRealEdgeCost V e ≤ 𝟘 := by
      rw [← omegaRealEnergyOn_singleton V e]
      exact h [e] hsingle
    have hzero : omegaRealEdgeCost V e = 𝟘 :=
      TreeR.le_antisymm hle (omegaRealEdgeCost_nonneg V e)
    exact (omegaRealEdgeCost_eq_zero_iff_drop_eq_zero V e).mp hzero
  · intro h F _
    rw [omegaRealZeroGradient_energyOn V h F]
    exact TreeR.le_refl _

theorem omegaRealZeroGradient_iff_constant
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (anchor : OmegaNode TreeN.zero) :
    OmegaRealZeroGradient V ↔ ∀ v, V v = V anchor := by
  constructor
  · intro h v
    have hEdges : ∀ e : OmegaOrientedEdge TreeN.zero,
        omegaRealEdgeDrop V e =
          omegaRealEdgeDrop (fun _ => V anchor) e := by
      intro e
      have hc : omegaRealEdgeDrop (fun _ : OmegaNode TreeN.zero => V anchor) e = 𝟘 := by
        change V anchor + -V anchor = 𝟘
        exact add_neg_cancel _
      exact (h e).trans hc.symm
    have hv := omegaRealEdgeDrop_eq_constant V (fun _ => V anchor) hEdges anchor v
    change V v = V anchor + (V anchor + -V anchor) at hv
    rw [add_neg_cancel, add_zero] at hv
    exact hv
  · intro h e
    change V e.1 + -V (omegaStep TreeN.zero e.1 e.2) = 𝟘
    rw [h e.1, h (omegaStep TreeN.zero e.1 e.2)]
    exact add_neg_cancel _

theorem omegaRealZeroEnergy_iff_constant
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (anchor : OmegaNode TreeN.zero) :
    OmegaRealZeroEnergy V ↔ ∀ v, V v = V anchor := by
  exact (omegaRealZeroEnergy_iff_zeroGradient V).trans
    (omegaRealZeroGradient_iff_constant V anchor)

theorem omegaPinnedReal_zeroEnergy_iff_zero
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    OmegaRealZeroEnergy A.potential ↔ A = omegaPinnedRealZero anchor := by
  constructor
  · intro h
    apply omegaPinnedReal_eq_of_edgeDrops
    intro e
    have hd := ((omegaRealZeroEnergy_iff_zeroGradient A.potential).mp h) e
    rw [hd]
    change (𝟘 : TreeR QStar) = 𝟘 + -𝟘
    rw [neg_zero, add_zero]
  · intro h
    rw [h]
    apply (omegaRealZeroEnergy_iff_zeroGradient _).mpr
    intro e
    change (𝟘 : TreeR QStar) + -𝟘 = 𝟘
    rw [neg_zero, add_zero]

theorem omegaPinnedReal_differenceZeroEnergy_iff_eq
    {anchor : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier anchor) :
    OmegaRealZeroEnergy (fun v => A.potential v + -B.potential v) ↔ A = B := by
  constructor
  · intro h
    apply omegaPinnedReal_eq_of_edgeDrops A B
    intro e
    have hd := ((omegaRealZeroEnergy_iff_zeroGradient _).mp h) e
    rw [omegaRealEdgeDrop_sub] at hd
    exact (sub_eq_zero_iff _ _).mp hd
  · intro h
    cases h
    apply (omegaRealZeroEnergy_iff_zeroGradient _).mpr
    intro e
    rw [omegaRealEdgeDrop_sub]
    exact add_neg_cancel _

theorem omegaPinnedRealRebase_zeroEnergy_iff
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero) :
    OmegaRealZeroEnergy (omegaPinnedRealRebase A b).potential ↔
      OmegaRealZeroEnergy A.potential := by
  constructor
  · intro h F hF
    have he := h F hF
    rw [omegaPinnedRealRebase_energyOn] at he
    exact he
  · intro h F hF
    rw [omegaPinnedRealRebase_energyOn]
    exact h F hF

end Rootless
end LocalStar
