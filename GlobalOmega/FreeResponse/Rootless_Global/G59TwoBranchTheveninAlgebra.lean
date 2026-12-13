import Rootless_Global.G58TheveninSeriesStep

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The binary junction is a special case of the fully proved finite parallel rule. -/
def omegaParallelTwo (P Q : OmegaTheveninProfile) : OmegaTheveninProfile :=
  omegaParallelProfile [P, Q]

/-- A nonnegative second branch cannot destroy positivity of the first. -/
theorem omegaParallelTwo_total_pos (P Q : OmegaTheveninProfile)
    (hp : 𝟘 < P.conductance) (hq : 𝟘 ≤ Q.conductance) :
    𝟘 < omegaWeightedTotal [P, Q] (fun R => R.conductance) := by
  have hw : ∀ R, InL R [P, Q] → 𝟘 ≤ R.conductance := by
    intro R hR
    cases hR with
    | inl h => rw [h]; exact le_of_lt hp
    | inr h =>
        cases h with
        | inl h => rw [h]; exact hq
        | inr h => exact h.elim
  exact omegaWeightedTotal_pos [P, Q] (fun R => R.conductance) hw P (Or.inl rfl) hp

/-- Two independent branches are exactly represented by the merged profile. -/
theorem omegaParallelTwo_energy (P Q : OmegaTheveninProfile)
    (hp : 𝟘 < P.conductance) (hq : 𝟘 ≤ Q.conductance)
    (x : QStar) :
    omegaTheveninEnergy P x + omegaTheveninEnergy Q x =
      omegaTheveninEnergy (omegaParallelTwo P Q) x := by
  have hC : omegaWeightedTotal [P, Q] (fun R => R.conductance) ≠ 𝟘 :=
    (ne_of_lt (omegaParallelTwo_total_pos P Q hp hq)).symm
  have h := omegaParallelProfile_energy [P, Q] hC x
  change omegaTheveninEnergy P x +
    (omegaTheveninEnergy Q x + 𝟘) =
    omegaTheveninEnergy (omegaParallelTwo P Q) x at h
  rw [add_zero] at h
  exact h

/-- The merged binary conductance is strictly positive. -/
theorem omegaParallelTwo_conductance_pos (P Q : OmegaTheveninProfile)
    (hp : 𝟘 < P.conductance) (hq : 𝟘 ≤ Q.conductance) :
    𝟘 < (omegaParallelTwo P Q).conductance :=
  omegaParallelTwo_total_pos P Q hp hq

/-- The binary junction's eliminated voltage is uniquely determined. -/
theorem omegaParallelTwo_centre_unique (P Q : OmegaTheveninProfile)
    (hp : 𝟘 < P.conductance) (hq : 𝟘 ≤ Q.conductance)
    (x : QStar)
    (hopt : omegaParallelEnergy [P, Q] x ≤
      omegaParallelEnergy [P, Q] (omegaParallelCentre [P, Q])) :
    x = omegaParallelCentre [P, Q] :=
  omegaParallelCentre_unique [P, Q]
    (omegaParallelTwo_total_pos P Q hp hq) x hopt

/-- The primitive-to-effective series conductance is positive. -/
theorem omegaSeriesEffectiveConductance_pos (c : QStar)
    (hc : 𝟘 < c) :
    𝟘 < omegaSeriesEffectiveConductance c := by
  have hle : (𝟙 : QStar) ≤ 𝟙 + c := by
    have h := add_le_add_left (𝟙 : QStar) (le_of_lt hc)
    rw [add_zero] at h
    exact h
  have hpos : (𝟘 : QStar) < 𝟙 + c :=
    lt_of_lt_of_le (TOField.zero_lt_one (K := QStar)) hle
  unfold omegaSeriesEffectiveConductance
  exact mul_pos hc (inv_pos hpos)

end Rootless
end LocalStar
