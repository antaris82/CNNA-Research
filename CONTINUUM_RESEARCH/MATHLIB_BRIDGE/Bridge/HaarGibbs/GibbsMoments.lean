import Bridge.HaarGibbs.WordToeplitz
import Bridge.HaarGibbs.GibbsWeights
-- CL-88 (claim 5b78e35e672546bba3481a202c2d72ca): accepted candidate GibbsMoments.lean, body verbatim; integrated as comparison module Bridge.HaarGibbs.GibbsMoments.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators Topology

namespace CNNAComparison.HaarGibbs

open Function Filter

noncomputable section

def probability (q : ℕ) (r : ℝ) (i : WordIndex q) : ℝ :=
  (partition q r)⁻¹ * r^(level q i)

theorem probability_hasSum (q : ℕ) (hq : 1 < q) (r : ℝ)
    (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1) :
    HasSum (probability q r) 1 := by
  have h := (word_weight_hasSum q hq r hr ht).mul_left ((partition q r)⁻¹)
  rwa [inv_mul_cancel₀ (ne_of_gt (partition_pos q hq r ht))] at h

theorem probability_nonneg (q : ℕ) (hq : 1 < q) (r : ℝ)
    (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1) (i : WordIndex q) :
    0 ≤ probability q r i :=
  mul_nonneg (inv_nonneg.mpr (partition_pos q hq r ht).le) (pow_nonneg hr _)

theorem probability_prefix {q : ℕ} (r : ℝ) (u : List (Fin q)) (i : WordIndex q) :
    probability q r (prefixIndex u i) = r^u.length * probability q r i := by
  rw [probability,probability,prefixIndex_level,pow_add]
  ring

theorem unitWord_norm {q : ℕ} (i : WordIndex q) : ‖unitWord i‖ = 1 := by
  rw [unitWord,lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),norm_one]

def gibbsTerm {q : ℕ} (r : ℝ) (A : WordHilbert q →L[ℂ] WordHilbert q) (i : WordIndex q) : ℂ :=
  (probability q r i : ℂ) * ⟪unitWord i,A (unitWord i)⟫_ℂ

theorem gibbs_term_summable {q : ℕ} (hq : 1 < q) (r : ℝ)
    (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1) (A : WordHilbert q →L[ℂ] WordHilbert q) :
    Summable (gibbsTerm r A) := by
  apply Summable.of_norm_bounded ((probability_hasSum q hq r hr ht).summable.mul_right ‖A‖)
  intro i
  rw [gibbsTerm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (probability_nonneg q hq r hr ht i)]
  apply mul_le_mul_of_nonneg_left _ (probability_nonneg q hq r hr ht i)
  calc
    ‖⟪unitWord i,A (unitWord i)⟫_ℂ‖ ≤ ‖unitWord i‖ * ‖A (unitWord i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖A‖ := by
      rw [unitWord_norm,one_mul]
      simpa only [unitWord_norm,mul_one] using A.le_opNorm (unitWord i)

def gibbs {q : ℕ} (r : ℝ) (A : WordHilbert q →L[ℂ] WordHilbert q) : ℂ :=
  ∑' i, gibbsTerm r A i

theorem gibbs_add {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1)
    (A B : WordHilbert q →L[ℂ] WordHilbert q) : gibbs r (A+B) = gibbs r A + gibbs r B := by
  unfold gibbs
  rw [← (gibbs_term_summable hq r hr ht A).tsum_add (gibbs_term_summable hq r hr ht B)]
  exact tsum_congr (fun i => by rw [gibbsTerm,gibbsTerm,gibbsTerm,add_apply,inner_add_right,mul_add])

theorem gibbs_smul {q : ℕ} (r : ℝ) (a : ℂ) (A : WordHilbert q →L[ℂ] WordHilbert q) :
    gibbs r (a • A) = a * gibbs r A := by
  unfold gibbs
  rw [← tsum_mul_left]
  exact tsum_congr (fun i => by
    rw [gibbsTerm,gibbsTerm,smul_apply,inner_smul_right]
    ring)

theorem gibbs_norm_le {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1)
    (A : WordHilbert q →L[ℂ] WordHilbert q) : ‖gibbs r A‖ ≤ ‖A‖ := by
  have hdom (i : WordIndex q) : ‖gibbsTerm r A i‖ ≤ probability q r i * ‖A‖ := by
    rw [gibbsTerm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (probability_nonneg q hq r hr ht i)]
    apply mul_le_mul_of_nonneg_left _ (probability_nonneg q hq r hr ht i)
    have h : ‖⟪unitWord i,A (unitWord i)⟫_ℂ‖ ≤ ‖unitWord i‖ * ‖A (unitWord i)‖ :=
      norm_inner_le_norm _ _
    have ha := A.le_opNorm (unitWord i)
    rw [unitWord_norm,one_mul] at h
    rw [unitWord_norm,mul_one] at ha
    exact h.trans ha
  have h₁ := gibbs_term_summable hq r hr ht A
  have h₂ := (probability_hasSum q hq r hr ht).mul_right ‖A‖
  calc
    ‖gibbs r A‖ ≤ ∑' i, ‖gibbsTerm r A i‖ := norm_tsum_le_tsum_norm h₁.norm
    _ ≤ ∑' i, probability q r i * ‖A‖ := h₁.norm.tsum_le_tsum hdom h₂.summable
    _ = ‖A‖ := by rw [h₂.tsum_eq,one_mul]

def gibbsFunctional {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1) :
    (WordHilbert q →L[ℂ] WordHilbert q) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    {toFun := gibbs r
     map_add' := gibbs_add hq r hr ht
     map_smul' := gibbs_smul r}
    1 (fun A => by rw [one_mul]; exact gibbs_norm_le hq r hr ht A)

theorem gibbs_identity {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1) :
    gibbs r (ContinuousLinearMap.id ℂ (WordHilbert q)) = 1 := by
  unfold gibbs
  calc
    _ = ∑' i, ((probability q r i : ℝ) : ℂ) := by
      apply tsum_congr
      intro i
      rw [gibbsTerm,ContinuousLinearMap.id_apply,inner_unitWord,unitWord,lp.single_apply_self,mul_one]
    _ = _ := by rw [← Complex.ofReal_tsum,(probability_hasSum q hq r hr ht).tsum_eq,Complex.ofReal_one]

theorem gibbs_positive {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1)
    (A : WordHilbert q →L[ℂ] WordHilbert q) :
    0 ≤ (gibbs r (A.adjoint.comp A)).re := by
  unfold gibbs
  change 0 ≤ Complex.reCLM (∑' i, gibbsTerm r (A.adjoint.comp A) i)
  rw [Complex.reCLM.map_tsum (gibbs_term_summable hq r hr ht _)]
  apply tsum_nonneg
  intro i
  change 0 ≤ (gibbsTerm r (A.adjoint.comp A) i).re
  rw [gibbsTerm,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (probability_nonneg q hq r hr ht i) (inner_self_nonneg (𝕜 := ℂ))

def moment {q : ℕ} (r : ℝ) (u v : List (Fin q)) : ℂ :=
  if u=v then (r^u.length : ℝ) else 0

theorem gibbs_monomial {q : ℕ} (hq : 1 < q) (r : ℝ) (hr : 0 ≤ r) (ht : (q : ℝ)*r < 1)
    (u v : List (Fin q)) : gibbs r (wordMonomial u v) = moment r u v := by
  classical
  by_cases hu : u = v
  · subst v
    unfold gibbs
    have hrng : Function.support (gibbsTerm r (wordMonomial u u)) ⊆ Set.range (prefixIndex u) := by
      intro i hi
      by_contra hn
      apply hi
      rw [gibbsTerm,word_monomial_diagonal,ite_eq_right (fun h => hn h.2),mul_zero]
    rw [← (prefixIndex_injective u).tsum_eq hrng,moment,ite_eq_left rfl]
    have hterm (i : WordIndex q) : gibbsTerm r (wordMonomial u u) (prefixIndex u i) =
        ((r^u.length : ℝ) : ℂ) * (probability q r i : ℂ) := by
      rw [gibbsTerm,word_monomial_diagonal,ite_eq_left ⟨rfl,⟨i,rfl⟩⟩,mul_one,
        probability_prefix,Complex.ofReal_mul]
    rw [tsum_congr hterm,tsum_mul_left,← Complex.ofReal_tsum,
      (probability_hasSum q hq r hr ht).tsum_eq,Complex.ofReal_one,mul_one]
  · rw [moment,ite_eq_right hu]
    unfold gibbs
    have hz (i : WordIndex q) : gibbsTerm r (wordMonomial u v) i = 0 := by
      rw [gibbsTerm,word_monomial_diagonal,ite_eq_right (fun h => hu h.1),mul_zero]
    rw [tsum_congr hz,tsum_zero]

theorem critical_wordMoment {q : ℕ} (hq : 1 < q) (u v : List (Fin q)) :
    Tendsto (fun β : ℝ => moment (stepFactor q β) u v) (𝓝[>] 1)
      (𝓝 (moment ((q : ℝ)⁻¹) u v)) := by
  have he : Continuous (fun β : ℝ => moment (stepFactor q β) u v) := by
    by_cases h : u = v
    · simp only [moment,ite_eq_left h,stepFactor]
      fun_prop
    · simp only [moment,ite_eq_right h]
      exact continuous_const
  have hl := he.continuousWithinAt (s := Set.Ioi (1 : ℝ)) (x := 1)
  change Tendsto _ (𝓝[>] 1) (𝓝 (moment (stepFactor q 1) u v)) at hl
  rw [stepFactor_critical q hq] at hl
  exact hl

end

end CNNAComparison.HaarGibbs
