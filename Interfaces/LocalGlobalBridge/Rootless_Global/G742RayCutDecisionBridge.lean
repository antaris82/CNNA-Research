import TreeAnalysis.RayDecisionPrinciples
import Rootless_Global.G206MonotoneModulusScope

open CSR CRing TField TOField

namespace LocalStar
namespace Rootless

theorem r198RayPair_delayedCutModulus {α : Type} [DecidableEq α]
    (r s : Ray α) (v : OmegaNode TreeN.zero) (c : TreeN) :
    (r = s ∨ RayDecision.RayDiff r s) ↔
      (∃ μ, TOField.IsModulus (omegaDelayedCutChain (RayDecision.diffTest r s) v c).energy μ) := by
  rw [omegaDelayedCutChain_modulus_iff_decision]
  constructor
  · intro h
    cases h with
    | inl he => exact Or.inr ((RayDecision.diffTest_all_false_iff r s).mpr he)
    | inr hd => exact Or.inl ((RayDecision.diffTest_exists_iff r s).mpr hd)
  · intro h
    cases h with
    | inl hd => exact Or.inr ((RayDecision.diffTest_exists_iff r s).mp hd)
    | inr he => exact Or.inl ((RayDecision.diffTest_all_false_iff r s).mp he)

theorem r198RayDecision_allDelayedCutModuli {α : Type} [DecidableEq α]
    {c₀ c₁ : α} (h01 : c₀ ≠ c₁) (v : OmegaNode TreeN.zero) (c : TreeN) :
    (∀ r s : Ray α, r = s ∨ RayDecision.RayDiff r s) ↔
      (∀ p, ∃ μ, TOField.IsModulus (omegaDelayedCutChain p v c).energy μ) :=
  (RayDecision.ray_eq_or_diff_iff_lpo h01).trans (omegaDelayedCutChain_all_moduli_iff_lpo v c).symm

theorem r198Ray_ne_diff_iff_scalar_inverse {α : Type} [DecidableEq α]
    {c₀ c₁ : α} (h01 : c₀ ≠ c₁) :
    (∀ r s : Ray α, r ≠ s → RayDecision.RayDiff r s) ↔
      (∀ x : TreeR QStar, x ≠ 𝟘 → ∃ y, x * y = 𝟙) :=
  (RayDecision.ray_ne_diff_iff_markov h01).trans (TreeR.inv_iff_markov (K := QStar)).symm

theorem r198Ray_eq_or_diff_iff_scalar_apart {α : Type} [DecidableEq α]
    {c₀ c₁ : α} (h01 : c₀ ≠ c₁) :
    (∀ r s : Ray α, r = s ∨ RayDecision.RayDiff r s) ↔ TreeR.ZeroOrApart QStar :=
  (RayDecision.ray_eq_or_diff_iff_lpo h01).trans (TreeR.zeroOrApart_iff_lpo (K := QStar)).symm

end Rootless
end LocalStar
