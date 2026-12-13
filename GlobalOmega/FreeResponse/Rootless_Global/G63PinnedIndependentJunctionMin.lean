import Rootless_Global.G62PinnedFiniteBranchGrammar

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The energy of independent primitive unit-edge series branches attached
    to a vertex whose voltage is prescribed.  Choices describe the voltages
    directly beyond the respective incoming edges. -/
def omegaPinnedIndependentSeriesEnergy (L : List OmegaPinnedFiniteBranch)
    (a : QStar) (z : OmegaPinnedFiniteBranch → QStar) : QStar :=
  sumL L (fun t => omegaSeriesEnergy (omegaPinnedBranchProfile t) a (z t))

/-- Minimising each free interior node separately minimises the whole forest
    when the attachment voltage is fixed.  No infinite conductance is used. -/
theorem omegaPinnedIndependentSeries_min (L : List OmegaPinnedFiniteBranch)
    (a : QStar) (z : OmegaPinnedFiniteBranch → QStar) :
    omegaPinnedIndependentSeriesEnergy L a
      (fun t => omegaSeriesOptimalNode (omegaPinnedBranchProfile t) a) ≤
    omegaPinnedIndependentSeriesEnergy L a z := by
  unfold omegaPinnedIndependentSeriesEnergy
  apply sumL_le
  intro t _
  exact omegaPinnedBranch_series_min t a (z t)

/-- Strict positivity of each primitive series step makes the family of
    independently optimised interior voltages unique on the input list. -/
theorem omegaPinnedIndependentSeries_unique (L : List OmegaPinnedFiniteBranch)
    (a : QStar) (z : OmegaPinnedFiniteBranch → QStar)
    (hopt : omegaPinnedIndependentSeriesEnergy L a z ≤
      omegaPinnedIndependentSeriesEnergy L a
        (fun t => omegaSeriesOptimalNode (omegaPinnedBranchProfile t) a)) :
    ∀ t, InL t L → z t =
      omegaSeriesOptimalNode (omegaPinnedBranchProfile t) a := by
  let low : OmegaPinnedFiniteBranch → QStar := fun t =>
    omegaSeriesEnergy (omegaPinnedBranchProfile t) a
      (omegaSeriesOptimalNode (omegaPinnedBranchProfile t) a)
  let high : OmegaPinnedFiniteBranch → QStar := fun t =>
    omegaSeriesEnergy (omegaPinnedBranchProfile t) a (z t)
  have hpoint : ∀ t, InL t L → low t ≤ high t := by
    intro t _
    exact omegaPinnedBranch_series_min t a (z t)
  have hupper : sumL L high ≤ sumL L low := by
    change sumL L high ≤ sumL L low at hopt
    exact hopt
  have hsum : sumL L low = sumL L high :=
    TOField.le_antisymm (sumL_le hpoint) hupper
  have hdiff : sumL L (fun t => high t + -low t) = 𝟘 := by
    rw [sumL_sub, ← hsum, add_neg_cancel]
  have hzero : ∀ t, InL t L → high t + -low t = 𝟘 :=
    sumL_eq_zero_nonneg
      (fun t ht => sub_nonneg_of_le (hpoint t ht)) hdiff
  intro t ht
  have he : high t = low t :=
    (LocalStar.sub_eq_zero_iff (high t) (low t)).mp (hzero t ht)
  have henergy : omegaSeriesEnergy (omegaPinnedBranchProfile t) a (z t) ≤
      omegaSeriesEnergy (omegaPinnedBranchProfile t) a
        (omegaSeriesOptimalNode (omegaPinnedBranchProfile t) a) := by
    change high t ≤ low t
    rw [he]
    exact TOField.le_refl _
  exact omegaSeriesOptimalNode_unique (omegaPinnedBranchProfile t) a (z t)
    (le_of_lt (omegaPinnedBranchProfile_pos t)) henergy

end Rootless
end LocalStar
