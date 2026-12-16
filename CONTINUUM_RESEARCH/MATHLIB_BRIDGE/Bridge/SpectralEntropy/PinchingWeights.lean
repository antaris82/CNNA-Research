import Bridge.SpectralEntropy.SpectralEntropyTail
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
-- CL-66 (claim bc370835ab1f4e8f9117824cddb5859a): accepted candidate PinchingWeights.lean, body verbatim; integrated as comparison module Bridge.SpectralEntropy.PinchingWeights.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.SpectralEntropy
open scoped BigOperators
noncomputable section

def diagonalIndexEquiv (I : Type*) : I ≃ {ij : I × I // ij.1 = ij.2} where
  toFun i := ⟨(i,i),rfl⟩
  invFun ij := ij.val.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    change i = j at h
    subst j
    rfl

theorem off_diagonal_square_mass {I : Type*} (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1) :
    HasSum (fun ij : {ij : I × I // ij.1 ≠ ij.2} => p ij.val.1 * p ij.val.2)
      (1 - ∑' i, (p i)^2) := by
  let f : I × I → ℝ := fun ij => p ij.1 * p ij.2
  have hf : Summable f := by
    apply (summable_prod_of_nonneg (fun x => mul_nonneg (hp x.1) (hp x.2))).mpr
    refine ⟨fun i => (hs.mul_left (p i)).summable, ?_⟩
    have e (i : I) : (∑' j, p i * p j) = p i := by
      rw [(hs.mul_left (p i)).tsum_eq, mul_one]
    exact hs.summable.congr (fun i => (e i).symm)
  have hc : HasSum f 1 := by simpa only [one_mul] using hs.mul hs hf
  let D : Set (I × I) := {ij | ij.1 = ij.2}
  have hh := hf.tsum_subtype_add_tsum_subtype_compl D
  have he : (∑' ij : D, f ij.val) = ∑' i, (p i)^2 := by
    have q := (diagonalIndexEquiv I).tsum_eq (fun ij : D => f ij.val)
    exact q.symm.trans (tsum_congr (fun i => (pow_two (p i)).symm))
  rw [he,hc.tsum_eq] at hh
  have hon := (hf.subtype Dᶜ).hasSum
  change HasSum (fun ij : {ij : I × I // ij.1 ≠ ij.2} => p ij.val.1 * p ij.val.2)
    (∑' ij : (Dᶜ : Set (I × I)), f ij.val) at hon
  have hh' : (∑' ij : (Dᶜ : Set (I × I)), f ij.val) = 1 - ∑' i, (p i)^2 := by linarith
  rwa [hh'] at hon

theorem uniform_tail_entropy (r : ℝ) (hr : 0 < r) (m : ℕ) (hm : 0 < m) :
    (∑ _i : Fin m, r/(m : ℝ)) = r ∧
    (∑ _i : Fin m, Real.negMulLog (r/(m : ℝ))) = r * (Real.log (m : ℝ) - Real.log r) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  constructor
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    field_simp
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Real.negMulLog, Real.log_div hr.ne' hm0.ne']
    field_simp
    ring

theorem tail_mass_no_uniform_log_bound (r : ℝ) (hr : 0 < r) (B : ℝ) :
    ∃ m : ℕ, 0 < m ∧ (∑ _i : Fin m, r/(m : ℝ)) = r ∧
      B < ∑ _i : Fin m, Real.negMulLog (r/(m : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (B/r + Real.log r))
  have h0 : (0 : ℝ) < (m : ℝ) := lt_trans (Real.exp_pos _) hm
  have hm0 : 0 < m := by exact_mod_cast h0
  have hlog := Real.log_lt_log (Real.exp_pos _) hm
  rw [Real.log_exp] at hlog
  obtain ⟨h₁,h₂⟩ := uniform_tail_entropy r hr m hm0
  refine ⟨m,hm0,h₁,?_⟩
  rw [h₂]
  have h := (div_lt_iff₀ hr).mp (show B/r < Real.log (m : ℝ) - Real.log r by linarith)
  rwa [mul_comm] at h

end
end CNNAComparison.SpectralEntropy
