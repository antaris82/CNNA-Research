import Rootless_Global.G57TheveninParallelProfiles

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- An extra primitive unit edge followed by an effective branch. The first
    weight is still the *primitive* unit conductance, the second is derived. -/
def omegaSeriesWeights (P : OmegaTheveninProfile) (x : QStar) :
    List (QStar × QStar) :=
  [(𝟙, x), (P.conductance, P.source)]

/-- Voltage at the interior node after eliminating it variationally. -/
def omegaSeriesOptimalNode (P : OmegaTheveninProfile) (x : QStar) : QStar :=
  omegaWeightedCenter (omegaSeriesWeights P x) Prod.fst Prod.snd

/-- Unminimised energy: a unit edge and the already-reduced branch. -/
def omegaSeriesEnergy (P : OmegaTheveninProfile) (x z : QStar) : QStar :=
  P.residual + (z + -x) * (z + -x) +
    P.conductance * ((z + -P.source) * (z + -P.source))

/-- Only a strictly nonnegative derived branch conductance is required. -/
theorem omegaSeriesWeights_nonneg (P : OmegaTheveninProfile) (x : QStar)
    (hc : 𝟘 ≤ P.conductance) :
    ∀ q, InL q (omegaSeriesWeights P x) → 𝟘 ≤ q.1 := by
  intro q hq
  unfold omegaSeriesWeights at hq
  cases hq with
  | inl h =>
      rw [h]
      exact TOField.zero_le_one (K := QStar)
  | inr h =>
      cases h with
      | inl h => rw [h]; exact hc
      | inr h => exact h.elim

/-- The unit primitive edge ensures strictly positive total conductance. -/
theorem omegaSeriesWeights_total_pos (P : OmegaTheveninProfile) (x : QStar)
    (hc : 𝟘 ≤ P.conductance) :
    𝟘 < omegaWeightedTotal (omegaSeriesWeights P x) Prod.fst := by
  exact omegaWeightedTotal_pos (omegaSeriesWeights P x) Prod.fst
    (omegaSeriesWeights_nonneg P x hc) (𝟙, x) (Or.inl rfl)
    (TOField.zero_lt_one (K := QStar))

/-- Algebraically this is exactly the two-entry weighted square energy,
    plus the pre-existing internal residual. -/
theorem omegaSeriesEnergy_decompose (P : OmegaTheveninProfile) (x z : QStar) :
    omegaSeriesEnergy P x z = P.residual +
      omegaWeightedSquareEnergy (omegaSeriesWeights P x) Prod.fst Prod.snd z := by
  unfold omegaSeriesEnergy omegaWeightedSquareEnergy omegaSeriesWeights
  change P.residual + (z + -x) * (z + -x) +
      P.conductance * ((z + -P.source) * (z + -P.source)) =
    P.residual +
      (𝟙 * ((z + -x) * (z + -x)) +
        (P.conductance * ((z + -P.source) * (z + -P.source)) + 𝟘))
  rw [one_mul, add_zero, ← add_assoc]

/-- A series junction has a constructive, unique optimal interior voltage. -/
theorem omegaSeriesOptimalNode_min (P : OmegaTheveninProfile) (x z : QStar)
    (hc : 𝟘 ≤ P.conductance) :
    omegaSeriesEnergy P x (omegaSeriesOptimalNode P x) ≤
      omegaSeriesEnergy P x z := by
  have hs := omegaWeightedSquareEnergy_min (omegaSeriesWeights P x)
    Prod.fst Prod.snd (omegaSeriesWeights_nonneg P x hc)
    (ne_of_lt (omegaSeriesWeights_total_pos P x hc)).symm z
  have hh := add_le_add_left P.residual hs
  rw [omegaSeriesEnergy_decompose, omegaSeriesEnergy_decompose]
  exact hh

/-- The same strict convexity establishes uniqueness, not just existence. -/
theorem omegaSeriesOptimalNode_unique (P : OmegaTheveninProfile) (x z : QStar)
    (hc : 𝟘 ≤ P.conductance)
    (hopt : omegaSeriesEnergy P x z ≤
      omegaSeriesEnergy P x (omegaSeriesOptimalNode P x)) :
    z = omegaSeriesOptimalNode P x := by
  have h := hopt
  rw [omegaSeriesEnergy_decompose, omegaSeriesEnergy_decompose] at h
  have hcancel (a : QStar) :
      (P.residual + a) + -P.residual = a := by
    rw [add_assoc, add_comm a (-P.residual), ← add_assoc,
      add_neg_cancel, zero_add]
  have he := add_le_add_right (-P.residual) h
  rw [hcancel, hcancel] at he
  exact omegaWeightedSquareEnergy_unique (omegaSeriesWeights P x)
    Prod.fst Prod.snd (omegaSeriesWeights_total_pos P x hc) z he

/-- Explicit rational formula for the optimising internal node. -/
theorem omegaSeriesOptimalNode_formula (P : OmegaTheveninProfile) (x : QStar) :
    omegaSeriesOptimalNode P x =
      inv (𝟙 + P.conductance) * (x + P.conductance * P.source) := by
  unfold omegaSeriesOptimalNode omegaWeightedCenter
    omegaWeightedTotal omegaWeightedMoment omegaSeriesWeights
  change inv (𝟙 + (P.conductance + 𝟘)) *
      (𝟙 * x + (P.conductance * P.source + 𝟘)) =
    inv (𝟙 + P.conductance) * (x + P.conductance * P.source)
  rw [add_zero, add_zero, one_mul]

/-- The predicted effective series conductance c/(1+c) is rational. -/
def omegaSeriesEffectiveConductance (c : QStar) : QStar :=
  c * inv (𝟙 + c)

theorem omegaSeriesEffectiveConductance_spec (c : QStar)
    (hc : 𝟘 ≤ c) :
    omegaSeriesEffectiveConductance c * (𝟙 + c) = c := by
  have hle : (𝟙 : QStar) ≤ 𝟙 + c := by
    have h := add_le_add_left (𝟙 : QStar) hc
    rw [add_zero] at h
    exact h
  have hpos : (𝟘 : QStar) < 𝟙 + c :=
    lt_of_lt_of_le (TOField.zero_lt_one (K := QStar)) hle
  unfold omegaSeriesEffectiveConductance
  rw [mul_assoc, LocalStar.inv_mul_self (ne_of_lt hpos).symm, mul_one]

end Rootless
end LocalStar
