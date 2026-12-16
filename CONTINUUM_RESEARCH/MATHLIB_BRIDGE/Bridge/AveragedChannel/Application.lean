import Bridge.AveragedChannel.Limit
import Bridge.AveragedChannel.NativeConverse
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Application.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Application.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter LocalStar LocalStar.Rootless
open scoped BigOperators ENNReal Topology
namespace CNNA.CL89
section Application

variable {E : Type*} [DecidableEq E] [Nonempty E] {q : ℕ}

theorem concrete_word_projection_error (F : Fin q × E ≃ E) (hq : 2 ≤ q) (i : Fin q) :
    ‖monomial (child F) [i] [i] - (q : ℝ)⁻¹ • (1 : H E →L[ℂ] H E)‖ =
      1 - (q : ℝ)⁻¹ := by
  apply le_antisymm _
    (norm_word_projection_error_lower (child F) hq (child_relations F) i)
  have hh : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hr : 0 ≤ (q : ℝ)⁻¹ := by positivity
  have hr' : (q : ℝ)⁻¹ ≤ 1 - (q : ℝ)⁻¹ := by
    have hc : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hh
    norm_num at hc
    linarith
  have hc : 0 ≤ 1 - (q : ℝ)⁻¹ := hr.trans hr'
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  rw [← show ‖(1 - (q : ℝ)⁻¹) • x‖ = (1 - (q : ℝ)⁻¹) * ‖x‖ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro e
  obtain ⟨⟨j,f⟩,rfl⟩ := F.surjective e
  change ‖(child F i (star (child F i) x)) (F (j,f)) - (q : ℝ)⁻¹ • x (F (j,f))‖ ≤ _
  rw [child_coord, back_coord]
  change ‖(if i = j then x (F (i,f)) else 0) - (q : ℝ)⁻¹ • x (F (j,f))‖ ≤ ‖(1 - (q : ℝ)⁻¹) • x (F (j,f))‖
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, sub_smul, one_smul]
  · rw [ite_eq_right hij, zero_sub, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right hr' (norm_nonneg _)

theorem concrete_lagged_word (F : Fin q × E ≃ E) (hq : 2 ≤ q) (i : Fin q) (n : ℕ) :
    let S := child F
    let X := (extend S)^[n] (monomial S [i] [i])
    X ∈ wordSpan (𝕜 := ℂ) S ∧ ‖X‖ ≤ 1 ∧
      Tendsto (fun k => (transfer S)^[k] X) atTop (𝓝 ((q : ℝ)⁻¹ • (1 : H E →L[ℂ] H E))) ∧
      ‖(transfer S)^[n] X - (q : ℝ)⁻¹ • (1 : H E →L[ℂ] H E)‖ = 1 - (q : ℝ)⁻¹ := by
  let S := child F
  let Q := monomial S [i] [i]
  have hS := child_relations F
  have hq₀ : q ≠ 0 := by omega
  have hX := extend_iter_projection S hS n Q (word_projection S hS i).1
    (word_projection S hS i).2
  refine ⟨extend_iter_mem_wordSpan S n Q (Submodule.subset_span ⟨([i],[i]),rfl⟩),
    norm_idempotent_le_one _ hX.1 hX.2, ?_, ?_⟩
  · apply (tendsto_add_atTop_iff_nat n).mp
    change Tendsto (fun k => (transfer S)^[k+n] ((extend S)^[n] Q)) atTop _
    simp only [Function.iterate_add_apply, transfer_iter_extend_iter S hq₀ hS]
    have h := tendsto_monomial S hq hS [i] [i]
    have hm : moment (q := q) [i] [i] = (q : ℝ)⁻¹ := by
      simp only [moment, List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte, pow_one]
    rw [hm] at h
    exact h
  · rw [transfer_iter_extend_iter S hq₀ hS]
    exact concrete_word_projection_error F hq i

end Application

noncomputable def selectedHarmonic (b : TreeN) : selectedH b →L[ℂ] selectedH b :=
  harmonic (selectedOperators b)

theorem selected_harmonic_exact (b : TreeN) :
    star (selectedHarmonic b) = selectedHarmonic b ∧
      selectedHarmonic b * selectedHarmonic b = selectedHarmonic b ∧
      ∀ x, selectedHarmonic b x = x ↔ Flow (childEquiv b) x :=
  harmonic_orthogonal_projector (childEquiv b) (degree_ge_two b)

theorem selected_harmonic_relaxation (b : TreeN) (n : ℕ) :
    let q := (degree b : ℝ)
    let p := (q - 1) / (q + 1)
    (transfer (selectedOperators b))^[n] (selectedHarmonic b) =
      p • (1 : selectedH b →L[ℂ] selectedH b) +
        (q⁻¹ ^ 2) ^ n • (selectedHarmonic b - p • (1 : selectedH b →L[ℂ] selectedH b)) :=
  harmonic_relaxation (selectedOperators b) (degree_ge_two b) (selected_relations b) n

theorem selected_word_closure_convergence (b : TreeN) (X : selectedH b →L[ℂ] selectedH b)
    (hX : X ∈ closure (wordSpan (𝕜 := ℂ) (selectedOperators b) : Set (selectedH b →L[ℂ] selectedH b))) :
    ∃ c : ℂ, Tendsto (fun n => (transfer (selectedOperators b))^[n] X) atTop
      (𝓝 (c • (1 : selectedH b →L[ℂ] selectedH b))) :=
  closure_exists_scalar_limit (𝕜 := ℂ) (selectedOperators b) (degree_ge_two b) (selected_relations b)
    (fun _ => rfl) hX

theorem selected_nonuniform (b : TreeN) (i : Fin (degree b)) (n : ℕ) :
    let S := selectedOperators b
    let X := (extend S)^[n] (monomial S [i] [i])
    X ∈ wordSpan (𝕜 := ℂ) S ∧ ‖X‖ ≤ 1 ∧
      Tendsto (fun k => (transfer S)^[k] X) atTop
        (𝓝 ((degree b : ℝ)⁻¹ • (1 : selectedH b →L[ℂ] selectedH b))) ∧
      ‖(transfer S)^[n] X - (degree b : ℝ)⁻¹ • (1 : selectedH b →L[ℂ] selectedH b)‖ =
        1 - (degree b : ℝ)⁻¹ :=
  concrete_lagged_word (childEquiv b) (degree_ge_two b) i n

end CNNA.CL89
