import Rootless_Global.G63PinnedIndependentJunctionMin

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Nonnegative conductance and residual imply a nonnegative quadratic energy. -/
theorem omegaProfile_energy_nonneg (P : OmegaTheveninProfile)
    (hC : 𝟘 ≤ P.conductance) (hK : 𝟘 ≤ P.residual) (x : QStar) :
    𝟘 ≤ omegaTheveninEnergy P x := by
  have hterm : 𝟘 ≤ P.conductance *
      ((x + -P.source) * (x + -P.source)) :=
    mul_nonneg hC (mul_self_nonneg _)
  have h := add_le_add hK hterm
  change 𝟘 + 𝟘 ≤ omegaTheveninEnergy P x at h
  rw [zero_add] at h
  exact h

/-- The weighted conflict term in a parallel reduction is nonnegative. -/
theorem omegaParallel_residual_nonneg (L : List OmegaTheveninProfile)
    (hC : ∀ P, InL P L → 𝟘 ≤ P.conductance)
    (hK : ∀ P, InL P L → 𝟘 ≤ P.residual) :
    𝟘 ≤ (omegaParallelProfile L).residual := by
  have hleft : 𝟘 ≤ sumL L (fun P => P.residual) := sumL_nonneg hK
  have hright : 𝟘 ≤ omegaWeightedSquareEnergy L
      (fun P => P.conductance) (fun P => P.source)
      (omegaParallelCentre L) := by
    unfold omegaWeightedSquareEnergy
    apply sumL_nonneg
    intro P hP
    exact mul_nonneg (hC P hP) (mul_self_nonneg _)
  have h := add_le_add hleft hright
  change 𝟘 + 𝟘 ≤ (omegaParallelProfile L).residual at h
  rw [zero_add] at h
  exact h

/-- The residual at a pinned node is a sum of nonnegative branch energies. -/
theorem omegaPinnedJunction_residual_nonneg (a : QStar)
    (L : List OmegaTheveninProfile)
    (hC : ∀ P, InL P L → 𝟘 ≤ P.conductance)
    (hK : ∀ P, InL P L → 𝟘 ≤ P.residual) :
    𝟘 ≤ (omegaPinnedJunctionProfile a L).residual := by
  change 𝟘 ≤ sumL L (fun P => omegaTheveninEnergy P a)
  apply sumL_nonneg
  intro P hP
  exact omegaProfile_energy_nonneg P (hC P hP) (hK P hP) a

/-- The extended finite grammar never produces a negative residual or a
    zero/negative effective conductance.  Both are derived invariants. -/
theorem omegaPinnedBranchProfile_admissible (t : OmegaPinnedFiniteBranch) :
    𝟘 < (omegaPinnedBranchProfile t).conductance ∧
      𝟘 ≤ (omegaPinnedBranchProfile t).residual := by
  induction t with
  | terminal a =>
      constructor
      · exact TOField.zero_lt_one (K := QStar)
      · exact TOField.le_refl _
  | extend t ih =>
      obtain ⟨hc, hk⟩ := ih
      constructor
      · change 𝟘 < omegaSeriesEffectiveConductance
          (omegaPinnedBranchProfile t).conductance
        exact omegaSeriesEffectiveConductance_pos _ hc
      · exact hk
  | merge l r hl hr =>
      obtain ⟨hcl, hkl⟩ := hl
      obtain ⟨hcr, hkr⟩ := hr
      constructor
      · exact omegaParallelTwo_conductance_pos _ _ hcl (le_of_lt hcr)
      · change 𝟘 ≤ (omegaParallelProfile
          [omegaPinnedBranchProfile l, omegaPinnedBranchProfile r]).residual
        apply omegaParallel_residual_nonneg
        · intro P hP
          cases hP with
          | inl he => rw [he]; exact le_of_lt hcl
          | inr he =>
              cases he with
              | inl he => rw [he]; exact le_of_lt hcr
              | inr he => exact he.elim
        · intro P hP
          cases hP with
          | inl he => rw [he]; exact hkl
          | inr he =>
              cases he with
              | inl he => rw [he]; exact hkr
              | inr he => exact he.elim
  | pinned a t ih =>
      obtain ⟨hc, hk⟩ := ih
      constructor
      · exact omegaPinnedJunction_conductance_pos a [omegaPinnedBranchProfile t]
      · change 𝟘 ≤ (omegaPinnedJunctionProfile a [omegaPinnedBranchProfile t]).residual
        apply omegaPinnedJunction_residual_nonneg
        · intro P hP
          cases hP with
          | inl he => rw [he]; exact le_of_lt hc
          | inr he => exact he.elim
        · intro P hP
          cases hP with
          | inl he => rw [he]; exact hk
          | inr he => exact he.elim

/-- Every syntactically generated branch has nonnegative attachment energy. -/
theorem omegaPinnedBranch_energy_nonneg (t : OmegaPinnedFiniteBranch)
    (x : QStar) :
    𝟘 ≤ omegaTheveninEnergy (omegaPinnedBranchProfile t) x := by
  obtain ⟨hc, hk⟩ := omegaPinnedBranchProfile_admissible t
  exact omegaProfile_energy_nonneg _ (le_of_lt hc) hk x

end Rootless
end LocalStar
