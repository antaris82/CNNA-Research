import Bridge.AveragedChannel.Quantitative
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Words.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Words.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter
open scoped BigOperators Topology
namespace CNNA.CL89

section Words
variable {A : Type*} [NormedRing A] [NormOneClass A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℝ A] [StarModule ℝ A]
variable {q : ℕ} (S : Fin q → A)

def word : List (Fin q) → A
  | [] => 1
  | i :: is => S i * word is

noncomputable def moment (u v : List (Fin q)) : ℝ :=
  if u = v then (q : ℝ)⁻¹ ^ u.length else 0

def monomial (u v : List (Fin q)) : A := word S u * star (word S v)

omit [NormOneClass A] [StarRing A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem word_append (u v : List (Fin q)) : word S (u ++ v) = word S u * word S v := by
  induction u with
  | nil => exact (one_mul _).symm
  | cons i u ih => simp only [List.cons_append, word, ih, mul_assoc]

omit [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem norm_word_le (hS : ChildRelations S) (u : List (Fin q)) : ‖word S u‖ ≤ 1 := by
  induction u with
  | nil => rw [word, norm_one]
  | cons i u ih =>
    rw [word]
    exact (norm_mul_le _ _).trans (by rw [norm_child S hS, one_mul]; exact ih)

omit [NormOneClass A] [CStarRing A] [StarModule ℝ A] in
theorem transfer_rotate (hS : ChildRelations S) (i : Fin q) (u : List (Fin q)) :
    transfer S (word S (i :: u)) = ((q : ℝ)⁻¹) • word S (u ++ [i]) := by
  rw [word, transfer_one_push S hS, word_append, word, word, mul_one]

omit [StarModule ℝ A] in
theorem norm_transfer_iter_word (hS : ChildRelations S) (n : ℕ)
    (u : List (Fin q)) (hu : u ≠ []) :
    ‖(transfer S)^[n] (word S u)‖ ≤ (q : ℝ)⁻¹ ^ n := by
  induction n generalizing u with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero]
    exact norm_word_le S hS u
  | succ n ih =>
    cases u with
    | nil => exact (hu rfl).elim
    | cons i u =>
      rw [Function.iterate_succ_apply, transfer_rotate S hS, transfer_iter_smul,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹),
        pow_succ, mul_comm ((q : ℝ)⁻¹)]
      have hne : u ++ [i] ≠ [] := by
        intro he
        have hbad : [i] = [] := (List.append_eq_nil_iff.mp he).2
        exact List.cons_ne_nil _ _ hbad
      exact mul_le_mul_of_nonneg_right (ih (u ++ [i]) hne) (by positivity)

omit [NormOneClass A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem monomial_push (i j : Fin q) (u v : List (Fin q)) :
    monomial S (i :: u) (j :: v) = S i * monomial S u v * star (S j) := by
  simp only [monomial, word, star_mul, mul_assoc]

omit [StarModule ℝ A] in
theorem tendsto_word (hq : 2 ≤ q) (hS : ChildRelations S)
    (u : List (Fin q)) (hu : u ≠ []) :
    Tendsto (fun n => (transfer S)^[n] (word S u)) atTop (𝓝 0) := by
  have hh : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_transfer_iter_word S hS n u hu)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hh))

theorem tendsto_monomial (hq : 2 ≤ q) (hS : ChildRelations S)
    (u v : List (Fin q)) :
    Tendsto (fun n => (transfer S)^[n] (monomial S u v)) atTop
      (𝓝 (moment (q := q) u v • (1 : A))) := by
  have hq₀ : q ≠ 0 := by omega
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [monomial, word, star_one, mul_one, moment, List.length_nil, ↓reduceIte,
        pow_zero, one_smul, transfer_iter_one S hq₀ hS]
      exact tendsto_const_nhds
    | cons j v =>
      simp only [monomial, word, one_mul, moment, (Ne.symm (List.cons_ne_nil j v)), ite_false, zero_smul,
        transfer_iter_star]
      have h := (tendsto_word S hq hS (j :: v) (List.cons_ne_nil _ _)).star
      simpa only [star_zero, Function.comp_apply, word] using h
  | cons i u ih =>
    cases v with
    | nil =>
      simp only [monomial, word, star_one, mul_one, moment, List.cons_ne_nil, ite_false,
        zero_smul]
      simpa only [word] using tendsto_word S hq hS (i :: u) (List.cons_ne_nil _ _)
    | cons j v =>
      apply (tendsto_add_atTop_iff_nat 1).mp
      simp only [monomial_push, Function.iterate_succ_apply, transfer_pair_push S hS]
      by_cases hij : i = j
      · subst j
        simp only [↓reduceIte, transfer_iter_smul]
        have hscalar : moment (q := q) (i :: u) (i :: v) =
            (q : ℝ)⁻¹ * moment (q := q) u v := by
          unfold moment
          simp only [List.cons.injEq, true_and, List.length_cons]
          split_ifs with h
          · rw [pow_succ, mul_comm]
          · rw [mul_zero]
        rw [hscalar, ← smul_smul]
        exact (ih v).const_smul _
      · simp only [Function.iterate_fixed (transfer_zero S),
          moment, List.cons.injEq, hij, false_and, ite_false, zero_smul]
        exact tendsto_const_nhds

end Words
end CNNA.CL89
