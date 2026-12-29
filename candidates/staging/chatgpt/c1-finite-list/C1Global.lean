import C1Omega
import C1Polar
import C1Shift
import Mathlib.Analysis.SpecificLimits.Basic

open LocalStar LocalStar.Rootless Energy Filter Topology
open scoped InnerProductSpace

namespace CNNAComparison

noncomputable section

def c1_mass (n : ℕ) : ℝ :=
    if n = 0 then 0 else if n = 1 then 1 / 8 else (1 - 1 / (n : ℝ)) ^ 2

theorem c1_mass_tail {n : ℕ} (hn : 2 ≤ n) : c1_mass n = (1 - 1 / (n : ℝ)) ^ 2 := by
    unfold c1_mass
    rw [ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n ≠ 1 by omega)]

private theorem mass_step (n : ℕ) : c1_mass n ≤ c1_mass (n + 1) := by
    by_cases h0 : n = 0
    · subst n
      norm_num [c1_mass]
    by_cases h1 : n = 1
    · subst n
      norm_num [c1_mass]
    have hn : 2 ≤ n := by omega
    have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [c1_mass_tail hn, c1_mass_tail (show 2 ≤ n + 1 by omega)]
    have hu : 1 / (n : ℝ) ≤ 1 := by
        rw [div_le_iff₀ (show (0 : ℝ) < n by linarith)]
        linarith
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu)
        (sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by exact_mod_cast Nat.le_succ n)) 1) 2

def c1_weight (j : TreeN) : ℝ := Real.sqrt (c1_mass (count j + 1) - c1_mass (count j))

theorem c1_weight_nonneg (j : TreeN) : 0 ≤ c1_weight j := Real.sqrt_nonneg _

theorem c1_weight_sq (n : ℕ) :
    c1_weight (path n) ^ 2 = c1_mass (n + 1) - c1_mass n := by
    rw [c1_weight, count_path, Real.sq_sqrt (sub_nonneg.mpr (mass_step n))]

theorem c1_weight_prefix (n : ℕ) :
    ∑ j ∈ Finset.range n, c1_weight (path j) ^ 2 = c1_mass n := by
    induction n with
    | zero => rw [Finset.range_zero, Finset.sum_empty, c1_mass, ite_eq_left rfl]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, c1_weight_sq]
        ring

theorem c1_weight_hasSum : HasSum (fun j => c1_weight j ^ 2) 1 := by
    let e : ℕ ≃ TreeN := ⟨path, count, count_path, path_count⟩
    apply e.hasSum_iff.mp
    change HasSum (fun j : ℕ => c1_weight (path j) ^ 2) 1
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _) _).mpr
    have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).pow 2
    rw [sub_zero, one_pow] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    rw [c1_weight_prefix, c1_mass_tail hn]

theorem c1_first_weights :
    c1_weight (path 0) = c1_weight (path 1) ∧ c1_weight (path 0) ^ 2 = 1 / 8 := by
    have h0 : c1_weight (path 0) ^ 2 = 1 / 8 := by rw [c1_weight_sq]; norm_num [c1_mass]
    have h1 : c1_weight (path 1) ^ 2 = 1 / 8 := by rw [c1_weight_sq]; norm_num [c1_mass]
    exact ⟨(sq_eq_sq₀ (c1_weight_nonneg _) (c1_weight_nonneg _)).mp (h0.trans h1.symm), h0⟩

local notation "V" => OmegaRealHilbert
local notation "A" => V →L[ℝ] V

def c1_K : A := c1_generator c1_weight c1_weight_hasSum

theorem c1_K_injective : Function.Injective c1_K := by
    have hne : path 0 ≠ path 1 := by
        intro he
        have h := congrArg count he
        rw [count_path, count_path] at h
        omega
    obtain ⟨he, h⟩ := c1_first_weights
    have ha : c1_weight (path 0) ≠ 0 := by
        intro hz
        rw [hz] at h
        norm_num at h
    exact c1_generator_injective c1_weight c1_weight_hasSum hne ha (he ▸ ha)

theorem c1_polar_shift (w : TreeN → ℝ) (hw : HasSum (fun j => w j ^ 2) 1)
    {a b : TreeN} (hab : a ≠ b) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ H J : A, star H = H ∧ (∀ x, 0 ≤ ⟪x, H x⟫_ℝ) ∧
        H * H = star (c1_generator w hw) * c1_generator w hw ∧
        DenseRange H ∧ c1_generator w hw = J * H ∧ Commute H J ∧
        (∀ x, ‖J x‖ = ‖x‖) ∧ (∀ x, J (J x) = -x) :=
    RealModulus.polar (c1_generator w hw) (c1_generator_skew w hw)
        (c1_generator_bound w hw) (c1_generator_injective w hw hab ha hb)

theorem c1_global :
    ∃ H J : A, star H = H ∧ (∀ x, 0 ≤ ⟪x, H x⟫_ℝ) ∧ H * H = star c1_K * c1_K ∧
        DenseRange H ∧ c1_K = J * H ∧ Commute H J ∧
        (∀ x, ‖J x‖ = ‖x‖) ∧ (∀ x, J (J x) = -x) ∧
        ∀ p : OmegaNode TreeN.zero,
            (∀ (xs : List V) (ε : ℝ), 0 < ε →
                ∃ X : R181ResponseExpr, ∀ x ∈ xs, ‖omegaRealResponseEval p X x - J x‖ < ε) ∧
            (∀ T ∈ omegaRealSectorAlgebra p, ∃ x : V, ‖x‖ = 1 ∧ 1 ≤ ‖T x - J x‖) ∧
            Metric.infDist J (omegaRealSectorAlgebra p : Set A) = 1 ∧
            Metric.infDist J (closure (omegaRealSectorAlgebra p : Set A)) = 1 := by
    obtain ⟨H, J, hs, hp, h2, hd, hk, hc, hi, hj⟩ := RealModulus.polar c1_K
        (c1_generator_skew _ c1_weight_hasSum) (c1_generator_bound _ c1_weight_hasSum) c1_K_injective
    exact ⟨H, J, hs, hp, h2, hd, hk, hc, hi, hj, fun p => c1_finite_tests_exact_distance p J hi hj⟩

open CSR in
theorem c1_named_global (p : OmegaNode TreeN.zero) :
    ∃ (H J : A) (j : R165Endo p),
        star H = H ∧ (∀ x, 0 ≤ ⟪x, H x⟫_ℝ) ∧ H * H = star c1_K * c1_K ∧
        DenseRange H ∧ c1_K = J * H ∧
        (∀ x, omegaRealEmbed p (j x) = J (omegaRealEmbed p x)) ∧
        (∀ x y, omegaHaarCompletion_pair p (j x) (j y) = omegaHaarCompletion_pair p x y) ∧
        (∀ x, j (j x) = omegaHaarCompletion_neg p x) ∧
        (∀ (xs : List (OmegaHaarNamedEnergyCompletion p)) (k : TreeN),
            ∃ X : R181ResponseExpr, ∀ x ∈ xs, omegaHaarCompletion_energy p
                (omegaHaarCompletion_difference p (r181ResponseEval p X x) (j x)) ≤
                    TreeR.ofQ (TOField.eps (K := QStar) k)) ∧
        (∀ X : R181ResponseExpr, ∃ x, omegaHaarCompletion_pair p x x = 𝟙 ∧
            𝟙 ≤ omegaHaarCompletion_energy p
                (omegaHaarCompletion_difference p (r181ResponseEval p X x) (j x))) := by
    obtain ⟨H, J, hs, hp, h2, hd, hk, _, hi, hj, _⟩ := c1_global
    obtain ⟨j, he, hu, hq⟩ := c1_on_named p J hi hj
    exact ⟨H, J, j, hs, hp, h2, hd, hk, he, hu, hq, c1_named_list p J j he,
        c1_native_distance_witness p j hu hq⟩

end

end CNNAComparison
