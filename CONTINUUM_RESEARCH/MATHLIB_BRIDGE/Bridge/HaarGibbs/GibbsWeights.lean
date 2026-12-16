import Bridge.HaarGibbs.WordLevels
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate GibbsWeights.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.GibbsWeights.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped BigOperators Topology

namespace CNNAComparison.HaarGibbs

open LocalStar LocalStar.Rootless CNNAComparison.InverseHaar Filter Function

noncomputable section

def levelGenerator (q n : ℕ) : ℝ :=
  Real.log ((q : ℝ) - 1) + (n : ℝ) * Real.log (q : ℝ)

def stepFactor (q : ℕ) (β : ℝ) : ℝ := Real.exp (-β * Real.log (q : ℝ))

def partition (q : ℕ) (r : ℝ) : ℝ := ((q : ℝ)-1) / (1-(q : ℝ)*r)

theorem generator_is_log_rate (q n : ℕ) (hq : 1 < q) :
    levelGenerator q n = Real.log (eig (q : ℝ) n) := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  rw [eig,Real.log_mul (ne_of_gt (sub_pos.mpr hqr)) (pow_ne_zero _ (by positivity)),Real.log_pow]
  rfl

theorem native_log_rate (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    Real.log (rationalValue (omegaHaarEnergyRate (TreeN.succ b) n)) =
      levelGenerator (count (TreeN.succ b)) (count n) := by
  have hq : 1 < count (TreeN.succ b) := by
    cases b with
    | nil => cases hb
    | cons c d => change 1 < count d + 1 + 1; omega
  rw [native_rate,← generator_is_log_rate _ _ hq]

theorem generator_step (q n : ℕ) :
    levelGenerator q (n+1) = levelGenerator q n + Real.log (q : ℝ) := by
  unfold levelGenerator
  push_cast
  ring

theorem level_boltzmann (q n : ℕ) (β : ℝ) :
    Real.exp (-β * levelGenerator q n) =
      Real.exp (-β * Real.log ((q : ℝ)-1)) * (stepFactor q β)^n := by
  rw [levelGenerator,stepFactor,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

private theorem level_weight_sum (q n : ℕ) (hq : 1 < q) (r : ℝ) :
    (∑' _ : Fin ((q-1)*q^n), r^n) = ((q : ℝ)-1) * ((q : ℝ)*r)^n := by
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hq.le,Nat.cast_one,mul_pow]
  ring

theorem word_weight_hasSum (q : ℕ) (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1) :
    HasSum (fun i : WordIndex q => r^(level q i)) (partition q r) := by
  apply (Equiv.hasSum_iff (wordPort q)).mp
  have hh : HasSum (fun n : ℕ => ((q : ℝ)-1) * ((q : ℝ)*r)^n) (partition q r) := by
    have hg := hasSum_geometric_of_lt_one (mul_nonneg (Nat.cast_nonneg _) hr) ht
    simpa only [partition,div_eq_mul_inv,one_div] using hg.mul_left ((q : ℝ)-1)
  have hs : Summable (fun i : Mode q => r^i.1) :=
    (summable_sigma_of_nonneg (fun _ => pow_nonneg hr _)).2
      ⟨fun _ => Summable.of_finite,hh.summable.congr (fun n => (level_weight_sum q n hq r).symm)⟩
  have hv : (∑' i : Mode q, r^i.1) = partition q r := by
    rw [hs.tsum_sigma]
    exact (tsum_congr (fun n => level_weight_sum q n hq r)).trans hh.tsum_eq
  exact (hv ▸ hs.hasSum).congr_fun (fun i => by
    change r^(level q (wordPort q i)) = r^i.1
    rw [word_port_level])

theorem word_weight_not_summable (q : ℕ) (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r)
    (ht : 1 ≤ (q : ℝ)*r) : ¬ Summable (fun i : WordIndex q => r^(level q i)) := by
  intro hs
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hs' : Summable (fun i : Mode q => r^i.1) := by
    have h := (Equiv.hasSum_iff (wordPort q)).mpr hs.hasSum
    exact (h.congr_fun (fun i => by
      change r^i.1 = r^(level q (wordPort q i))
      rw [word_port_level])).summable
  have hl := ((summable_sigma_of_nonneg (fun _ : Mode q => pow_nonneg hr _)).mp hs').2
  have hgeom : Summable (fun n : ℕ => ((q : ℝ)*r)^n) := by
    apply (hl.congr (fun n => level_weight_sum q n hq r)).mul_left (((q : ℝ)-1)⁻¹) |>.congr
    intro n
    rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr hq')),one_mul]
  have hnorm := summable_geometric_iff_norm_lt_one.mp hgeom
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hr)] at hnorm
  exact not_lt_of_ge ht hnorm

theorem partition_pos (q : ℕ) (hq : 1 < q) (r : ℝ) (ht : (q : ℝ)*r < 1) :
    0 < partition q r :=
  div_pos (sub_pos.mpr (by exact_mod_cast hq)) (sub_pos.mpr ht)

theorem stepFactor_critical (q : ℕ) (hq : 1 < q) :
    stepFactor q 1 = ((q : ℝ)⁻¹) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  rw [stepFactor,neg_one_mul,Real.exp_neg,Real.exp_log hp]

theorem stepFactor_supercritical (q : ℕ) (hq : 1 < q) (β : ℝ) (hβ : 1 < β) :
    (q : ℝ)*stepFactor q β < 1 := by
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := lt_trans zero_lt_one hqr
  have hl := Real.log_pos hqr
  rw [stepFactor]
  conv_lhs => arg 1; rw [← Real.exp_log hp]
  rw [← Real.exp_add,← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  nlinarith

theorem boltzmann_partition (q : ℕ) (hq : 1 < q) (β : ℝ) (hβ : 1 < β) :
    HasSum (fun i : WordIndex q => Real.exp (-β * levelGenerator q (level q i)))
      (Real.exp (-β * Real.log ((q : ℝ)-1)) * partition q (stepFactor q β)) := by
  have h := word_weight_hasSum q hq (stepFactor q β) (Real.exp_pos _).le
    (stepFactor_supercritical q hq β hβ)
  exact (h.mul_left _).congr_fun (fun i => level_boltzmann q (level q i) β)

theorem no_critical_boltzmann_partition (q : ℕ) (hq : 1 < q) :
    ¬ Summable (fun i : WordIndex q => Real.exp (-1 * levelGenerator q (level q i))) := by
  intro hs
  let c := Real.exp (-1 * Real.log ((q : ℝ)-1))
  have hc : c ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hr : 0 ≤ ((q : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hq))
  have h := word_weight_not_summable q hq ((q : ℝ)⁻¹) hr (by rw [mul_inv_cancel₀ hq0])
  apply h
  apply (hs.mul_left c⁻¹).congr
  intro i
  rw [level_boltzmann,stepFactor_critical q hq]
  change c⁻¹ * (c * _) = _
  rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]

end

end CNNAComparison.HaarGibbs
