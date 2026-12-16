import Bridge.HaarGibbs.WordGenerator
import Bridge.HaarGibbs.GibbsCyclicity
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate NormalizedGauge.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.NormalizedGauge.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators Topology

namespace CNNAComparison.HaarGibbs

open LocalStar LocalStar.Rootless CNNAComparison.InverseHaar Filter

noncomputable section

def normalizedGenerator (q n : ℕ) : ℝ := (n : ℝ) * Real.log (q : ℝ)

theorem normalized_generator_eq_log_ratio (q n : ℕ) (hq : 1 < q) :
    normalizedGenerator q n = Real.log (eig (q : ℝ) n / ((q : ℝ)-1)) := by
  have hp : (q : ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hq))
  rw [eig,mul_div_cancel_left₀ _ hp,Real.log_pow]
  rfl

theorem normalized_native_generator (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    Real.log (rationalValue (omegaHaarEnergyRate (TreeN.succ b) n) / ((count (TreeN.succ b) : ℝ)-1)) =
      normalizedGenerator (count (TreeN.succ b)) (count n) := by
  have hq : 1 < count (TreeN.succ b) := by
    cases b with
    | nil => cases hb
    | cons c d => change 1 < count d + 1 + 1; omega
  rw [native_rate,normalized_generator_eq_log_ratio _ _ hq]

theorem normalized_boltzmann_term (q n : ℕ) (β : ℝ) :
    Real.exp (-β * normalizedGenerator q n) = (stepFactor q β)^n := by
  rw [normalizedGenerator,stepFactor,← Real.exp_nat_mul]
  congr 1
  ring

theorem partition_explicit (q : ℕ) (hq : 1 < q) (β : ℝ) :
    partition q (stepFactor q β) = ((q : ℝ)-1)/(1-(q : ℝ)^(1-β)) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have he : (q : ℝ) * stepFactor q β = (q : ℝ)^(1-β) := by
    rw [stepFactor,Real.rpow_def_of_pos hp]
    conv_lhs => arg 1; rw [← Real.exp_log hp]
    rw [← Real.exp_add]
    congr 1
    ring
  unfold partition
  rw [he]

theorem normalized_gibbs_partition (q : ℕ) (hq : 1 < q) (β : ℝ) (hβ : 1 < β) :
    HasSum (fun i : WordIndex q => Real.exp (-β * normalizedGenerator q (level q i)))
      (((q : ℝ)-1)/(1-(q : ℝ)^(1-β))) := by
  rw [← partition_explicit q hq]
  exact (word_weight_hasSum q hq (stepFactor q β) (Real.exp_pos _).le
    (stepFactor_supercritical q hq β hβ)).congr_fun (fun i => normalized_boltzmann_term q (level q i) β)

theorem critical_normalized_partition_diverges (q : ℕ) (hq : 1 < q) :
    ¬ Summable (fun i : WordIndex q => Real.exp (-1 * normalizedGenerator q (level q i))) := by
  intro h
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hq))
  apply word_weight_not_summable q hq ((q : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg _))
    (by rw [mul_inv_cancel₀ hn])
  exact h.congr (fun i => by rw [normalized_boltzmann_term,stepFactor_critical q hq])

theorem gibbs_beta_monomial {q : ℕ} (hq : 1 < q) (β : ℝ) (hβ : 1 < β) (u v : List (Fin q)) :
    gibbs (stepFactor q β) (wordMonomial u v) =
      if u=v then (((q : ℝ)^(-β * (u.length : ℝ)) : ℝ) : ℂ) else 0 := by
  rw [gibbs_monomial hq (stepFactor q β) (Real.exp_pos _).le (stepFactor_supercritical q hq β hβ),moment]
  have hp : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have he : (stepFactor q β)^u.length = (q : ℝ)^(-β*(u.length : ℝ)) := by
    rw [stepFactor,← Real.exp_nat_mul,Real.rpow_def_of_pos hp]
    congr 1
    ring
  rw [he]

theorem actual_gibbs_word_limit {q : ℕ} (hq : 1 < q) (u v : List (Fin q)) :
    Tendsto (fun β : ℝ => gibbs (stepFactor q β) (wordMonomial u v)) (𝓝[>]1)
      (𝓝 (moment ((q : ℝ)⁻¹) u v)) := by
  apply (critical_wordMoment hq u v).congr'
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact (gibbs_monomial hq (stepFactor q β) (Real.exp_pos _).le (stepFactor_supercritical q hq _ hβ) u v).symm

theorem actual_gibbs_vacuum_limit {q : ℕ} (hq : 1 < q) :
    Tendsto (fun β : ℝ => (gibbs (stepFactor q β) (vacuum (q := q))).re) (𝓝[>]1) (𝓝 0) := by
  apply (critical_vacuum_balance q hq).congr'
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [gibbs_vacuum_mass hq (stepFactor q β) (Real.exp_pos _).le (stepFactor_supercritical q hq _ hβ),
    Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.ofReal_re,zero_mul,sub_zero]

theorem moment_refinement {q : ℕ} (r : ℝ) (u v : List (Fin q)) :
    (∑ a : Fin q, moment r (u++[a]) (v++[a])) = ((q : ℂ)*(r : ℂ)) * moment r u v := by
  by_cases hu : u = v
  · subst v
    simp only [moment,ite_true,List.length_append,List.length_singleton,pow_succ,
      Complex.ofReal_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · have hn (a : Fin q) : u++[a] ≠ v++[a] := fun he => hu (List.append_left_injective [a] he)
    simp only [moment,ite_eq_right hu,ite_eq_right (hn _),Finset.sum_const_zero,mul_zero]

theorem critical_cuntz_refinement {q : ℕ} (hq : 1 < q) (u v : List (Fin q)) :
    (∑ a : Fin q, moment ((q : ℝ)⁻¹) (u++[a]) (v++[a])) = moment ((q : ℝ)⁻¹) u v := by
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hq))
  rw [moment_refinement,Complex.ofReal_inv,Complex.ofReal_natCast,mul_inv_cancel₀ hn,one_mul]


end

end CNNAComparison.HaarGibbs
