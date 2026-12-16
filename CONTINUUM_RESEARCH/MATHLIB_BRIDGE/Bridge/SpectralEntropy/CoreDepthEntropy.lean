import Bridge.SpectralEntropy.SpectralEntropyTail
import Bridge.NumberEvaluation
import Phase3_0098.ResolutionInformation
-- CL-66 (claim bc370835ab1f4e8f9117824cddb5859a): accepted candidate CoreDepthEntropy.lean, body verbatim; integrated as comparison module Bridge.SpectralEntropy.CoreDepthEntropy.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.SpectralEntropy
open LocalStar LocalStar.Rootless Energy FTree Ground CSR TField TOField
open scoped BigOperators
noncomputable section

def depthWeight (q : TreeN) (u : R186DiracCore q) (n : ℕ) : ℝ :=
  rationalValue (p3cvCoreDepthShare q (path n) u)

def coreDepthEntropy (q : TreeN) (u : R186DiracCore q) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N+1), Real.negMulLog (depthWeight q u n)

theorem depthFold_real (f : TreeN → QStar) (N : ℕ) :
    rationalValue (p3cvDepthFold f (path N)) = ∑ n ∈ Finset.range (N+1), rationalValue (f (path n)) := by
  induction N with
  | zero =>
    change rationalValue (f TreeN.zero) =
      ∑ n ∈ Finset.range (0+1), rationalValue (f (path n))
    rw [Finset.sum_range_one]
    rfl
  | succ N ih =>
    change rationalValue (p3cvDepthFold f (path N) + f (path (N+1))) =
      ∑ n ∈ Finset.range ((N+1)+1), rationalValue (f (path n))
    rw [rational_add, ih, Finset.sum_range_succ (fun n => rationalValue (f (path n))) (N+1)]

theorem depthWeight_normalized (q : TreeN) (u : R186DiracCore q) (N : ℕ)
    (h₁ : Energy.VanishFrom u.1.fn (TreeN.succ (path N)))
    (h₂ : Energy.VanishFrom u.2.fn (TreeN.succ (path N)))
    (hu : r186DiracPair q u u ≠ 𝟘) :
    (∑ n ∈ Finset.range (N+1), depthWeight q u n) = 1 := by
  change (∑ n ∈ Finset.range (N+1), rationalValue (p3cvCoreDepthShare q (path n) u)) = 1
  rw [← depthFold_real (fun d => p3cvCoreDepthShare q d u) N, p3cv_core_depth_share_sum q (path N) u h₁ h₂ hu, rational_one]

theorem depthWeight_nonnegative (q : TreeN) (u : R186DiracCore q)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙)
    (hu : 𝟘 < r186DiracPair q u u) (n : ℕ) : 0 ≤ depthWeight q u n := by
  have h := (rational_le _ _).mp (p3cv_core_depth_share_nonneg q (path n) u hq hp hu)
  rwa [rational_zero] at h

theorem coreDepthEntropy_invariant (q : TreeN) (u : R186DiracCore q) (N : ℕ) (n : TreeN) (k : QStar)
    (hq : (𝟘 : QStar) < natCast q) (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) :
    coreDepthEntropy q (p3cuCoreIterate q k n u) N = coreDepthEntropy q u N := by
  unfold coreDepthEntropy
  apply Finset.sum_congr rfl
  intro i _
  unfold depthWeight
  rw [p3cv_core_depth_share_invariant q (path i) n k u hq hp]

theorem projection_loss_entropy_countercheck :
    (1/2 : ℝ) < 1 ∧ Real.negMulLog 1 + Real.negMulLog 0 <
      Real.negMulLog (1/2) + Real.negMulLog (1/2) := by
  norm_num only [Real.negMulLog_zero, Real.negMulLog_one, _root_.add_zero]
  constructor
  · norm_num
  · have hl := Real.log_neg (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
    rw [Real.negMulLog]
    linarith only [hl]

end
end CNNAComparison.SpectralEntropy
