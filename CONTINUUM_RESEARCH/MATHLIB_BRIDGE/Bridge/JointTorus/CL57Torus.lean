import Bridge.JointTorus.CL57Joint
import Mathlib.Analysis.Fourier.AddCircleMulti
-- CL-57 (claim 4ed688b3197043bf9351a9c862617eab): accepted candidate file candidates/CL-57/4ed688b3197043bf9351a9c862617eab/CL57Torus.lean, body verbatim; integrated as comparison module Bridge.JointTorus.CL57Torus.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open Filter MeasureTheory UnitAddTorus AddCircle
open scoped BigOperators Topology

namespace CL57
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev PlaneTorus := UnitAddTorus Bool

def jointStep : PlaneTorus := fun s =>
    (AddCircle.homeomorphCircle one_ne_zero).symm
        ⟨multiplier s, mem_sphere_zero_iff_norm.mpr (multiplier_norm s)⟩

theorem jointStep_toCircle (s : Bool) : (AddCircle.toCircle (jointStep s) : ℂ) = multiplier s := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact congrArg Subtype.val ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _)

private theorem monomial_step (r : Bool → ℤ) (k : ℕ) :
    mFourier r (k • jointStep) = jointCharacter (r false) (r true) ^ k := by
    simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_bool, Pi.smul_apply,
        fourier_apply, AddCircle.toCircle_zsmul, AddCircle.toCircle_nsmul,
        Circle.coe_zpow, Circle.coe_pow, jointStep_toCircle, jointCharacter, mul_pow]
    have hp (s : Bool) : (multiplier s ^ k) ^ r s = (multiplier s ^ r s) ^ k := by
        simp only [← zpow_natCast, ← zpow_mul]
        rw [Int.mul_comm]
    rw [hp true,hp false,mul_comm]

private theorem integral_fourier_ne_zero (n : ℤ) (hn : n ≠ 0) :
    (∫ x : UnitAddCircle, fourier n x) = 0 := by
    have h := (orthonormal_iff_ite.mp (orthonormal_fourier (T := (1:ℝ)))) 0 n
    change (∫ x : AddCircle (1:ℝ), fourier n x ∂AddCircle.haarAddCircle) = 0
    simpa only [Ne.symm hn, ite_false, ContinuousMap.inner_toLp, ← fourier_neg, ← fourier_add,
        neg_zero, zero_add, add_zero] using h

private theorem integral_monomial_ne_zero (r : Bool → ℤ) (hr : r ≠ 0) :
    (∫ x : PlaneTorus, mFourier r x) = 0 := by
    rw [mFourier,ContinuousMap.coe_mk,MeasureTheory.integral_fintype_prod_volume_eq_prod]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
    exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_fourier_ne_zero _ hi)

def actualMean (N : ℕ) (f : C(PlaneTorus,ℂ)) : ℂ :=
    (∑ k ∈ Finset.range N, f (k • jointStep)) / (N : ℂ)

private theorem monomial_means (r : Bool → ℤ) :
    Tendsto (fun N => actualMean N (mFourier r)) atTop (𝓝 (∫ x : PlaneTorus, mFourier r x)) := by
    by_cases hr : r = 0
    · subst r
      rw [mFourier_zero]
      have hI : (∫ x : PlaneTorus, (1 : C(PlaneTorus,ℂ)) x) = 1 := by
          simp only [ContinuousMap.one_apply, integral_const, probReal_univ, one_smul]
      rw [hI]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      simp only [actualMean,ContinuousMap.one_apply,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      exact (div_self (by exact_mod_cast (Nat.ne_of_gt hN))).symm
    · rw [integral_monomial_ne_zero r hr]
      have h : r false ≠ 0 ∨ r true ≠ 0 := by
          contrapose! hr
          funext i
          cases i
          · exact hr.1
          · exact hr.2
      simpa only [actualMean,monomial_step] using actual_character_means_zero _ _ h

private def meansGood : Submodule ℂ C(PlaneTorus,ℂ) where
    carrier := {f | Tendsto (fun n => actualMean n f) atTop (𝓝 (∫ x, f x))}
    zero_mem' := by simp [actualMean]
    add_mem' := by
        intro f g hf hg
        have hFi := f.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure PlaneTorus)) (HasCompactSupport.of_compactSpace _)
        have hGi := g.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure PlaneTorus)) (HasCompactSupport.of_compactSpace _)
        change Tendsto _ _ (𝓝 (∫ x, f x + g x))
        rw [integral_add hFi hGi]
        simpa only [actualMean,ContinuousMap.add_apply,Finset.sum_add_distrib,add_div] using hf.add hg
    smul_mem' := by
        intro c f hf
        change Tendsto _ _ (𝓝 (∫ x, c • f x))
        rw [integral_smul]
        simpa only [actualMean,ContinuousMap.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_div_assoc]
            using (tendsto_const_nhds (x := c)).mul hf

private theorem mean_bounded (N : ℕ) (f : C(PlaneTorus,ℂ)) : ‖actualMean N f‖ ≤ ‖f‖ := by
    by_cases hN : N = 0
    · simp [actualMean,hN]
    have hn : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [actualMean,norm_div,Complex.norm_natCast,div_le_iff₀ hn]
    calc
        _ ≤ ∑ k ∈ Finset.range N, ‖f (k • jointStep)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, ‖f‖ :=
            Finset.sum_le_sum (fun k _ => f.norm_coe_le_norm _)
        _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

private theorem mean_sub (N : ℕ) (f g : C(PlaneTorus,ℂ)) :
    actualMean N f - actualMean N g = actualMean N (f-g) := by
    simp only [actualMean,ContinuousMap.sub_apply,Finset.sum_sub_distrib,sub_div]

theorem actual_torus_equidistribution (f : C(PlaneTorus,ℂ)) :
    Tendsto (fun N => actualMean N f) atTop (𝓝 (∫ x, f x)) := by
    let L := Submodule.span ℂ (Set.range (mFourier (d := Bool)))
    have hGood : L ≤ meansGood := Submodule.span_le.2 (by
        rintro _ ⟨r,rfl⟩
        exact monomial_means r)
    have hDense : f ∈ closure (L : Set C(PlaneTorus,ℂ)) := by
        change f ∈ L.topologicalClosure
        rw [show L.topologicalClosure = ⊤ from span_mFourier_closure_eq_top]
        trivial
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hDense (ε/3) (by positivity)
    have hG := Metric.tendsto_nhds.mp (show Tendsto (fun n => actualMean n g) atTop (𝓝 (∫ x, g x)) from hGood hg)
        (ε/3) (by positivity)
    have hgInt := g.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure PlaneTorus)) (HasCompactSupport.of_compactSpace _)
    have hfInt := f.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure PlaneTorus)) (HasCompactSupport.of_compactSpace _)
    have hInt : dist (∫ x, g x) (∫ x, f x) ≤ ‖g-f‖ := by
        rw [dist_eq_norm,← integral_sub hgInt hfInt]
        have hnorm := norm_integral_le_of_norm_le_const
            (μ := (volume : Measure PlaneTorus))
            (Filter.Eventually.of_forall (fun x => (g-f).norm_coe_le_norm x))
        simpa only [probReal_univ,mul_one,ContinuousMap.sub_apply] using hnorm
    filter_upwards [hG] with N hN
    have hAvg : dist (actualMean N f) (actualMean N g) ≤ ‖f-g‖ := by
        rw [dist_eq_norm,mean_sub]
        exact mean_bounded _ _
    have hsmall : ‖f-g‖ < ε/3 := by simpa only [dist_eq_norm] using hfg
    have hsmall' : ‖g-f‖ < ε/3 := by rwa [norm_sub_rev]
    have htri := dist_triangle (actualMean N f) (actualMean N g) (∫ x, f x)
    have htri' := dist_triangle (actualMean N g) (∫ x, g x) (∫ x, f x)
    linarith

theorem actual_torus_orbit_dense : DenseRange (fun k : ℕ => k • jointStep) := by
    intro x
    by_contra hx
    rw [Metric.mem_closure_iff] at hx
    push Not at hx
    obtain ⟨ε,hε,hAvoid⟩ := hx
    let b : PlaneTorus → ℝ := fun y => max (ε - dist x y) 0
    have hc : Continuous b := by fun_prop
    have hn (y : PlaneTorus) : 0 ≤ b y := le_max_right _ _
    have hb : b x ≠ 0 := by
        change max (ε - dist x x) 0 ≠ 0
        rw [dist_self,sub_zero,max_eq_left hε.le]
        exact hε.ne'
    have hPos : 0 < ∫ y, b y :=
        hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
            (HasCompactSupport.of_compactSpace _) hn hb
    let f : C(PlaneTorus,ℂ) := ⟨fun y => (b y : ℂ), Complex.continuous_ofReal.comp hc⟩
    have hzero (N : ℕ) : actualMean N f = 0 := by
        unfold actualMean
        have hsum : (∑ k ∈ Finset.range N, f (k • jointStep)) = 0 := by
            apply Finset.sum_eq_zero
            intro k _
            have hk := hAvoid (k • jointStep) ⟨k,rfl⟩
            change (↑(max (ε - dist x (k • jointStep)) 0) : ℂ) = 0
            rw [max_eq_right (sub_nonpos.mpr hk),Complex.ofReal_zero]
        rw [hsum,zero_div]
    have hlim := actual_torus_equidistribution f
    simp only [hzero] at hlim
    have hEq : (0 : ℂ) = ∫ y, f y := tendsto_nhds_unique tendsto_const_nhds hlim
    change (0 : ℂ) = ∫ y, (b y : ℂ) at hEq
    rw [integral_complex_ofReal] at hEq
    exact hPos.ne' (by exact_mod_cast hEq.symm)

theorem actual_character_correlation (r : Bool → ℤ) (k : ℕ) :
    (∫ x : PlaneTorus, star (mFourier r x) * mFourier r (x + k • jointStep)) =
        jointCharacter (r false) (r true) ^ k := by
    have hm (x y : PlaneTorus) : mFourier r (x+y) = mFourier r x * mFourier r y := by
        simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul,
            Finset.prod_mul_distrib]
    have hn (x : PlaneTorus) : ‖mFourier r x‖ = 1 := by
        simp only [mFourier,ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,Finset.prod_const_one]
    have he (x : PlaneTorus) : star (mFourier r x) * mFourier r (x + k • jointStep) =
        jointCharacter (r false) (r true) ^ k := by
        rw [hm,← mul_assoc,mul_comm (star (mFourier r x)) (mFourier r x),Complex.star_def,Complex.mul_conj,
            ← Complex.sq_norm,hn,one_pow,Complex.ofReal_one,one_mul,monomial_step]
    simp only [he,integral_const,probReal_univ,one_smul]

theorem actual_centered_character_not_mixing (r : Bool → ℤ) (hr : r ≠ 0) :
    (∫ x : PlaneTorus, mFourier r x) = 0 ∧
        ∀ k : ℕ, ‖∫ x : PlaneTorus, star (mFourier r x) * mFourier r (x + k • jointStep)‖ = 1 := by
    refine ⟨integral_monomial_ne_zero r hr,?_⟩
    intro k
    rw [actual_character_correlation,norm_pow,jointCharacter,norm_mul,
        zpow_modulus_one,zpow_modulus_one,one_mul,one_pow]

theorem actual_torus_equidistribution_from (x : PlaneTorus) (f : C(PlaneTorus,ℂ)) :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, f (x + k • jointStep)) / (N : ℂ))
        atTop (𝓝 (∫ y : PlaneTorus, f y)) := by
    let g : C(PlaneTorus,ℂ) := ⟨fun y => f (x+y), by fun_prop⟩
    have hg : (∫ y : PlaneTorus, g y) = ∫ y : PlaneTorus, f y :=
        integral_add_left_eq_self x (μ := (volume : Measure PlaneTorus)) (f := f)
    have h := actual_torus_equidistribution g
    rw [hg] at h
    exact h

end
end CL57
