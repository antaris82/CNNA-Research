import Bridge.SpectralEntropy.SpectralEntropyTail
import Bridge.InverseHaar.InverseHaarLevelSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
-- CL-66 (claim bc370835ab1f4e8f9117824cddb5859a): accepted candidate CountedRateEntropy.lean, body verbatim; integrated as comparison module Bridge.SpectralEntropy.CountedRateEntropy.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.SpectralEntropy
open scoped BigOperators
noncomputable section

def countedRate {J : ℕ → Type*} (q : ℕ) (i : Σ n, J n) : ℝ :=
  InverseHaar.eig (q : ℝ) i.1

theorem countedRate_ge_one {J : ℕ → Type*} (q : ℕ) (hq : 2 ≤ q) (i : Σ n, J n) :
    1 ≤ countedRate q i := by
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h₁ : 1 ≤ (q : ℝ)-1 := by linarith
  have h₂ : 1 ≤ (q : ℝ)^i.1 := one_le_pow₀ (by linarith)
  unfold countedRate InverseHaar.eig
  nlinarith only [mul_le_mul h₁ h₂ zero_le_one (by linarith : 0 ≤ (q : ℝ)-1)]

theorem counted_zeta_two {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (q : ℕ) (hq : 2 ≤ q)
    (hc : ∀ n, (Fintype.card (J n) : ℝ) = InverseHaar.eig (q : ℝ) n) :
    HasSum (fun i : Σ n, J n => ((countedRate q i)⁻¹)^2) ((q : ℝ)/((q : ℝ)-1)^2) := by
  have hr : (1 : ℝ) < q := by exact_mod_cast Nat.lt_of_succ_le hq
  let f : (Σ n, J n) → ℝ := fun i => ((countedRate q i)⁻¹)^2
  have hs₀ (n : ℕ) : Summable (fun j : J n => f ⟨n,j⟩) := (hasSum_fintype _).summable
  have hg (n : ℕ) : (∑' j : J n, f ⟨n,j⟩) =
      InverseHaar.eig (q : ℝ) n * ((InverseHaar.eig (q : ℝ) n)⁻¹)^2 := by
    simp only [f, countedRate, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]
  have hsL := InverseHaar.weighted_square_hasSum hr
  have hs : Summable f := (summable_sigma_of_nonneg fun _ => sq_nonneg _).mpr
    ⟨hs₀,hsL.summable.congr fun n => (hg n).symm⟩
  have ht : (∑' i, f i) = (q : ℝ)/((q : ℝ)-1)^2 := by
    rw [hs.tsum_sigma' hs₀]
    simpa only [hg] using hsL.tsum_eq
  exact ht ▸ hs.hasSum

theorem counted_entropy_approx {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (q : ℕ) (hq : 2 ≤ q)
    (hc : ∀ n, (Fintype.card (J n) : ℝ) = InverseHaar.eig (q : ℝ) n)
    (p : (Σ n, J n) → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hm : Summable (fun i => p i * (countedRate q i)^2))
    (L : ℝ) (hL : 0 < L) (S : Finset (Σ n, J n)) (hS : ∀ i, i ∈ S ↔ countedRate q i ≤ L) :
    0 ≤ (∑' i, Real.negMulLog (p i)) - ∑ i ∈ S, Real.negMulLog (p i) ∧
    (∑' i, Real.negMulLog (p i)) - (∑ i ∈ S, Real.negMulLog (p i)) ≤
      (2/L) * (∑' i, p i * (countedRate q i)^2) + ((q : ℝ)/((q : ℝ)-1)^2)/L^2 := by
  have hz := counted_zeta_two q hq hc
  have hh := finite_entropy_error p (countedRate q) hp hp1
    (countedRate_ge_one q hq) hm hz.summable L hL S hS
  rw [hz.tsum_eq] at hh
  exact ⟨hh.1, hh.2.trans_eq (by ring)⟩

end
end CNNAComparison.SpectralEntropy
