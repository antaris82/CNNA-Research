import Rootless_Global.G325FiniteRealEdgeSurjectivity
import Rootless_Global.G0j46RealZeroEnergyRigidity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- Unrestricted minimization over all pinned finite-energy potentials.
    There is intentionally no prescribed terminal trace or end boundary. -/
def OmegaUnconstrainedEnergyMinimum {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a) : Prop :=
  ∀ B : OmegaPinnedRealEnergyCarrier a,
    ∀ F : List (OmegaOrientedEdge TreeN.zero), NodupL F →
      omegaRealEnergyOn A.potential F ≤ omegaRealEnergyOn B.potential F

/-- The zero potential has zero energy on every finite primitive edge probe. -/
theorem omegaPinnedRealZero_energyOn (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaPinnedRealZero a).potential F = 𝟘 := by
  apply omegaRealZeroGradient_energyOn
  intro e
  change (𝟘 : TreeR QStar) + -𝟘 = 𝟘
  rw [neg_zero, add_zero]

/-- Without a fixed boundary condition, minimization forces the zero state. -/
theorem omegaUnconstrainedEnergyMinimum_iff_zero
    {a : OmegaNode TreeN.zero} (A : OmegaPinnedRealEnergyCarrier a) :
    OmegaUnconstrainedEnergyMinimum A ↔ A = omegaPinnedRealZero a := by
  constructor
  · intro h
    apply (omegaPinnedReal_zeroEnergy_iff_zero A).mp
    intro F hF
    have hh := h (omegaPinnedRealZero a) F hF
    rw [omegaPinnedRealZero_energyOn a F] at hh
    exact hh
  · intro h B F hF
    rw [h, omegaPinnedRealZero_energyOn a F]
    exact omegaRealEnergyOn_nonneg B.potential F

/-- This obstruction applies to every nonzero global harmonic mode as well. -/
theorem omegaNonzeroPinnedEnergy_not_unconstrained_minimum
    {a : OmegaNode TreeN.zero} (A : OmegaPinnedRealEnergyCarrier a)
    (h : A ≠ omegaPinnedRealZero a) :
    ¬ OmegaUnconstrainedEnergyMinimum A := by
  intro hmin
  exact h ((omegaUnconstrainedEnergyMinimum_iff_zero A).mp hmin)

/-- A directly checkable nonzero witness at any Omega node suffices. -/
theorem omegaNonzeroValue_not_unconstrained_minimum
    {a : OmegaNode TreeN.zero} (A : OmegaPinnedRealEnergyCarrier a)
    (v : OmegaNode TreeN.zero) (hv : A.potential v ≠ 𝟘) :
    ¬ OmegaUnconstrainedEnergyMinimum A := by
  apply omegaNonzeroPinnedEnergy_not_unconstrained_minimum A
  intro heq
  have hh := congrArg (fun X : OmegaPinnedRealEnergyCarrier a => X.potential v) heq
  exact hv hh


/-- The zero potential has an *attained* global energy supremum of zero. -/
theorem omegaPinnedRealZero_energy_isLUB (a : OmegaNode TreeN.zero) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaPinnedRealZero a).potential) 𝟘 := by
  constructor
  · intro x hx
    obtain ⟨F, hF, rfl⟩ := hx
    rw [omegaPinnedRealZero_energyOn a F]
    exact TreeR.le_refl _
  · intro y hy
    apply hy
    exact ⟨[], by trivial, rfl⟩

/-- Honest global comparison: both compared energies must possess an LUB.
    The premise does not assume a universal (constructively unavailable)
    energy supremum for every bounded-energy Omega potential. -/
def OmegaUnconstrainedGlobalEnergyMinimum {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a) (E : TreeR QStar) : Prop :=
  TreeR.IsLUB (OmegaRealSampleEnergySet A.potential) E ∧
    ∀ (B : OmegaPinnedRealEnergyCarrier a) (EB : TreeR QStar),
      TreeR.IsLUB (OmegaRealSampleEnergySet B.potential) EB → E ≤ EB

/-- Even under the weaker, genuinely global LUB-based notion, a minimizer
    without prescribed boundary data is forced to be the zero potential. -/
theorem omegaUnconstrainedGlobalMinimum_eq_zero {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a) (E : TreeR QStar)
    (h : OmegaUnconstrainedGlobalEnergyMinimum A E) :
    A = omegaPinnedRealZero a := by
  have hE0 : E ≤ 𝟘 := h.2 (omegaPinnedRealZero a) 𝟘
    (omegaPinnedRealZero_energy_isLUB a)
  apply (omegaPinnedReal_zeroEnergy_iff_zero A).mp
  intro F hF
  have hEF : omegaRealEnergyOn A.potential F ≤ E :=
    h.1.1 _ ⟨F, hF, rfl⟩
  exact TreeR.le_trans hEF hE0

/-- Conversely, the zero potential is a global minimum whenever the
    competitor's global LUB is actually supplied. -/
theorem omegaPinnedRealZero_global_minimum (a : OmegaNode TreeN.zero) :
    OmegaUnconstrainedGlobalEnergyMinimum (omegaPinnedRealZero a) 𝟘 := by
  constructor
  · exact omegaPinnedRealZero_energy_isLUB a
  · intro B EB hB
    have hh : OmegaRealSampleEnergySet B.potential 𝟘 :=
      ⟨[], by trivial, rfl⟩
    exact hB.1 𝟘 hh

end Rootless
end LocalStar
