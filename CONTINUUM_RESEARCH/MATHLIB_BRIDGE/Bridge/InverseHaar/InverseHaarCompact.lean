import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
-- CL-84 (claim 43878daddc4740f5ae69b397535fc9a8): accepted candidate InverseHaarCompact.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.InverseHaarCompact.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open Filter
open scoped ENNReal Topology

namespace CNNAComparison.InverseHaar

noncomputable section

abbrev Coeff (ι : Type*) := lp (fun _ : ι => ℝ) 2

variable {ι : Type*}

private theorem bounded_mem (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (x : Coeff ι) :
    Memℓp (fun i => a i * x i) 2 := by
  apply (lp.memℓp (C • x)).mono'
  intro i
  change ‖a i * x i‖ ≤ ‖C * x i‖
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)

def multiplier (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) : Coeff ι →L[ℝ] Coeff ι :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => a i * x i, bounded_mem a C hC ha x⟩
      map_add' := by
        intro x y
        ext i
        change a i * (x i + y i) = a i * x i + a i * y i
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        ext i
        change a i * (c * x i) = c * (a i * x i)
        exact mul_left_comm _ _ _ }
    C (by
      intro x
      calc
        ‖(⟨fun i => a i * x i, bounded_mem a C hC ha x⟩ : Coeff ι)‖ ≤ ‖C • x‖ := by
          apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          intro i
          change ‖a i * x i‖ ≤ ‖C * x i‖
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
        _ = C * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hC])

theorem multiplier_apply (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (x : Coeff ι) (i : ι) :
    multiplier a C hC ha x i = a i * x i := rfl

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
variable [DecidableEq ι]

def finiteMultiplier (a : ι → ℝ) (s : Finset ι) : Coeff ι →L[ℝ] Coeff ι :=
  ∑ i ∈ s, (lp.singleContinuousLinearMap ℝ (fun _ : ι => ℝ) 2 i).comp
    ((a i) • lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i)

theorem finiteMultiplier_apply (a : ι → ℝ) (s : Finset ι) (x : Coeff ι) (j : ι) :
    finiteMultiplier a s x j = if j ∈ s then a j * x j else 0 := by
  rw [finiteMultiplier, sum_apply]
  simp only [lp.coeFn_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, smul_apply, lp.evalCLM, LinearMap.mkContinuous_apply, lp.evalₗ_apply,
    smul_eq_mul, lp.coeFn_single, Pi.single_apply]
  rw [Finset.sum_ite_eq]

theorem finiteMultiplier_compact (a : ι → ℝ) (s : Finset ι) :
    IsCompactOperator (finiteMultiplier a s) := by
  rw [finiteMultiplier]
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply IsCompactOperator.add _ ih
    let u : Coeff ι →L[ℝ] ℝ := (a i) • lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i
    have hc : IsCompactOperator (id : ℝ → ℝ) :=
      isCompactOperator_id_iff_locallyCompactSpace.mpr inferInstance
    exact (hc.comp_clm u).clm_comp (lp.singleContinuousLinearMap ℝ (fun _ : ι => ℝ) 2 i)

theorem multiplier_cutoff_norm (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (s : Finset ι) (ε : ℝ) (hε : 0 ≤ ε)
    (ht : ∀ i ∉ s, ‖a i‖ ≤ ε) :
    ‖multiplier a C hC ha - finiteMultiplier a s‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  calc
    ‖(multiplier a C hC ha - finiteMultiplier a s) x‖ ≤ ‖ε • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro i
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply,
        multiplier_apply, finiteMultiplier_apply]
      change ‖a i * x i - (if i ∈ s then a i * x i else 0)‖ ≤ ‖ε * x i‖
      by_cases hi : i ∈ s
      · simp only [hi, ite_true, sub_self, norm_zero]
        exact norm_nonneg _
      · simp only [hi, ite_false, sub_zero, norm_mul, Real.norm_of_nonneg hε]
        exact mul_le_mul_of_nonneg_right (ht i hi) (norm_nonneg _)
    _ = ε * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hε]

theorem multiplier_compact (a : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ i, ‖a i‖ ≤ C) (s : ℕ → Finset ι) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 ≤ ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (ht : ∀ n i, i ∉ s n → ‖a i‖ ≤ ε n) :
    IsCompactOperator (multiplier a C hC ha) := by
  apply isCompactOperator_of_tendsto (l := atTop)
    (F := fun n => finiteMultiplier a (s n)) _ (Eventually.of_forall fun n => finiteMultiplier_compact a (s n))
  rw [Metric.tendsto_nhds]
  intro d hd
  filter_upwards [(Metric.tendsto_nhds.mp hzero) d hd] with n hn
  rw [dist_comm, dist_eq_norm]
  exact (multiplier_cutoff_norm a C hC ha (s n) (ε n) (hε n) (ht n)).trans_lt
    (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hε n)] using hn)

end

end CNNAComparison.InverseHaar
