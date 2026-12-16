import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
-- CL-66 (claim bc370835ab1f4e8f9117824cddb5859a): accepted candidate BinaryLevelZeta.lean, body verbatim; integrated as comparison module Bridge.SpectralEntropy.BinaryLevelZeta.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.SpectralEntropy
open Filter
open scoped BigOperators Topology
noncomputable section

def lengthsEquiv (A : Type*) : (Σ n : ℕ, List.Vector A n) ≃ List A where
  toFun x := x.2.val
  invFun x := ⟨x.length,⟨x,rfl⟩⟩
  left_inv := by
    rintro ⟨n, w, hw⟩
    subst n
    rfl
  right_inv _ := rfl

def binaryListRate {A : Type*} (w : List A) : ℝ := (2 : ℝ)^w.length

theorem binaryListRate_ge_one {A : Type*} (w : List A) : 1 ≤ binaryListRate w := by
  unfold binaryListRate
  exact one_le_pow₀ (by norm_num)

theorem binary_level_count (A : Type*) [Fintype A] (hA : Fintype.card A = 2) (n : ℕ) :
    Fintype.card (List.Vector A n) = 2^n := by
  rw [card_vector, hA]

theorem binary_zeta_level (A : Type*) [Fintype A] (hA : Fintype.card A = 2) (n : ℕ) :
    (∑' v : List.Vector A n, ((binaryListRate v.val)⁻¹)^2) = ((2 : ℝ)⁻¹)^n := by
  have he (v : List.Vector A n) : ((binaryListRate v.val)⁻¹)^2 = (((2 : ℝ)^n)⁻¹)^2 := by
    rw [binaryListRate, v.prop]
  simp only [he, tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    binary_level_count A hA, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_two, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℝ) ≠ 0)),
    one_mul, inv_pow]

theorem binary_zeta_two_sum (A : Type*) [Fintype A] (hA : Fintype.card A = 2) :
    HasSum (fun w : List A => ((binaryListRate w)⁻¹)^2) 2 := by
  let f : (Σ n : ℕ, List.Vector A n) → ℝ := fun w => ((binaryListRate w.2.val)⁻¹)^2
  have hfL (n : ℕ) : Summable (fun v : List.Vector A n => f ⟨n,v⟩) := (hasSum_fintype _).summable
  have hsum : HasSum (fun n : ℕ => ((2 : ℝ)⁻¹)^n) 2 := by
    have h := hasSum_geometric_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    simpa only [show (1 - (2 : ℝ)⁻¹)⁻¹ = 2 from by norm_num] using h
  have he (n : ℕ) : (∑' v : List.Vector A n, f ⟨n,v⟩) = ((2 : ℝ)⁻¹)^n :=
    binary_zeta_level A hA n
  have hf : Summable f := (summable_sigma_of_nonneg fun _ => sq_nonneg _).mpr
    ⟨hfL, hsum.summable.congr (fun n => (he n).symm)⟩
  have hf' : HasSum f 2 := by
    have h : (∑' w, f w) = 2 := by
      rw [hf.tsum_sigma' hfL]
      simpa only [he] using hsum.tsum_eq
    exact h ▸ hf.hasSum
  exact (lengthsEquiv A).hasSum_iff.mp hf'


def binaryListPrefix (A : Type*) [Fintype A] [DecidableEq A] (N : ℕ) : Finset (List A) :=
  (Finset.range (N+1)).biUnion fun n => Finset.univ.image (fun w : List.Vector A n => w.val)

theorem mem_binaryListPrefix {A : Type*} [Fintype A] [DecidableEq A] (N : ℕ) (w : List A) :
    w ∈ binaryListPrefix A N ↔ w.length ≤ N := by
  unfold binaryListPrefix
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
    rw [v.prop]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  · intro hn
    exact ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
      Finset.mem_image.mpr ⟨⟨w,rfl⟩, Finset.mem_univ _,rfl⟩⟩


theorem binary_error_tends_zero (M : ℝ) :
    Tendsto (fun n : ℕ => (2/(2 : ℝ)^n)*M + 2/((2 : ℝ)^n)^2) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have he (n : ℕ) : (2/(2 : ℝ)^n)*M + 2/((2 : ℝ)^n)^2 =
      (2*M)*((2 : ℝ)⁻¹)^n + 2*(((2 : ℝ)⁻¹)^n)^2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, ← inv_pow]
    ring
  simpa only [he, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
    (tendsto_const_nhds (x := 2*M)).mul h |>.add ((tendsto_const_nhds (x := (2 : ℝ))).mul (h.pow 2))

theorem converge_of_binary_error (p : ℕ → ℝ) (H M : ℝ)
    (hp : ∀ n, 0 ≤ H-p n ∧ H-p n ≤ (2/(2 : ℝ)^n)*M + 2/((2 : ℝ)^n)^2) :
    Tendsto p atTop (𝓝 H) := by
  have h : Tendsto (fun n => H-p n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (binary_error_tends_zero M)
      (fun n => (hp n).1) (fun n => (hp n).2)
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x:=H)).sub h

end
end CNNAComparison.SpectralEntropy
