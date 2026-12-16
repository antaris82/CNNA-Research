import Bridge.AveragedChannel.Words
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Closure.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Closure.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open Filter
open scoped BigOperators Topology
namespace CNNA.CL89

section Closure
variable {A : Type*} [NormedRing A] [NormOneClass A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℝ A] [StarModule ℝ A]
variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] [SMulCommClass ℝ 𝕜 A]
variable {q : ℕ} (S : Fin q → A)

def wordSpan : Submodule 𝕜 A :=
  Submodule.span 𝕜 (Set.range fun uv : List (Fin q) × List (Fin q) => monomial S uv.1 uv.2)

omit [NormOneClass A] [CStarRing A] [StarModule ℝ A] in
theorem transfer_scalar (t : 𝕜) (X : A) :
    transfer S (t • X) = t • transfer S X := by
  simp only [transfer, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  exact smul_comm _ _ _

omit [NormOneClass A] [CStarRing A] [StarModule ℝ A] in
theorem transfer_iter_scalar (n : ℕ) (t : 𝕜) (X : A) :
    (transfer S)^[n] (t • X) = t • (transfer S)^[n] X := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, transfer_scalar]

theorem tendsto_wordSpan (hq : 2 ≤ q) (hS : ChildRelations S)
    (P : A →ₗ[𝕜] A) (hP : ∀ u v, P (monomial S u v) = moment (q := q) u v • (1 : A))
    {X : A} (hX : X ∈ wordSpan (𝕜 := 𝕜) S) :
    Tendsto (fun n => (transfer S)^[n] X) atTop (𝓝 (P X)) := by
  refine Submodule.span_induction (p := fun y _ =>
    Tendsto (fun n => (transfer S)^[n] y) atTop (𝓝 (P y))) ?_ ?_ ?_ ?_ hX
  · intro y hy
    obtain ⟨⟨u,v⟩, rfl⟩ := hy
    rw [hP]
    exact tendsto_monomial S hq hS u v
  · simp only [Function.iterate_fixed (transfer_zero S), map_zero]
    exact tendsto_const_nhds
  · intro x y _ _ hx hy
    simp only [transfer_iter_add, map_add]
    exact hx.add hy
  · intro t x _ hx
    simp only [transfer_iter_scalar, map_smul]
    exact hx.const_smul t

theorem tendsto_wordClosure (hq : 2 ≤ q) (hS : ChildRelations S)
    (P : A →ₗ[𝕜] A) (hP : ∀ u v, P (monomial S u v) = moment (q := q) u v • (1 : A))
    (hPN : ∀ X, ‖P X‖ ≤ ‖X‖)
    {X : A} (hX : X ∈ closure (wordSpan (𝕜 := 𝕜) S : Set A)) :
    Tendsto (fun n => (transfer S)^[n] X) atTop (𝓝 (P X)) := by
  have hq₀ : q ≠ 0 := by omega
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨Y, hY, hd⟩ := Metric.mem_closure_iff.mp hX (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_wordSpan S hq hS P hP hY)
    (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h₁ : dist ((transfer S)^[n] X) ((transfer S)^[n] Y) ≤ dist X Y := by
    simp only [dist_eq_norm, ← transfer_iter_sub]
    exact norm_transfer_iter_le S hq₀ hS _ _
  have h₂ : dist (P Y) (P X) ≤ dist X Y := by
    rw [dist_comm, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hPN _
  have h₃ := dist_triangle ((transfer S)^[n] X) ((transfer S)^[n] Y) (P X)
  have h₄ := dist_triangle ((transfer S)^[n] Y) (P Y) (P X)
  have h₅ := hN n hn
  linarith

omit [NormOneClass A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] [SMulCommClass ℝ 𝕜 A] in
theorem extend_mem_wordSpan (X : A) (hX : X ∈ wordSpan (𝕜 := 𝕜) S) :
    extend S X ∈ wordSpan (𝕜 := 𝕜) S := by
  refine Submodule.span_induction (p := fun y _ => extend S y ∈ wordSpan (𝕜 := 𝕜) S)
    ?_ ?_ ?_ ?_ hX
  · intro y hy
    obtain ⟨⟨u,v⟩, rfl⟩ := hy
    unfold extend
    apply Submodule.sum_mem
    intro i _
    rw [← monomial_push]
    exact Submodule.subset_span ⟨(i :: u,i :: v),rfl⟩
  · simp only [extend, mul_zero, zero_mul, Finset.sum_const_zero, Submodule.zero_mem]
  · intro x y _ _ hx hy
    simp only [extend, mul_add, add_mul, Finset.sum_add_distrib]
    exact Submodule.add_mem _ hx hy
  · intro t x _ hx
    simp only [extend, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
    exact Submodule.smul_mem _ _ hx

omit [NormOneClass A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] [SMulCommClass ℝ 𝕜 A] in
theorem extend_iter_mem_wordSpan (n : ℕ) (X : A) (hX : X ∈ wordSpan (𝕜 := 𝕜) S) :
    (extend S)^[n] X ∈ wordSpan (𝕜 := 𝕜) S := by
  induction n with
  | zero => exact hX
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact extend_mem_wordSpan S _ ih

omit [NormOneClass A] [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem norm_idempotent_le_one (P : A) (hP : P * P = P) (hs : star P = P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [hs, hP] at h
  nlinarith [norm_nonneg P]

omit [NormOneClass A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem word_projection (hS : ChildRelations S) (i : Fin q) :
    let P := monomial S [i] [i]
    P * P = P ∧ star P = P := by
  have h := hS i i
  simp only [↓reduceIte] at h
  simp only [monomial, word, mul_one, star_mul, star_star]
  constructor
  · calc
      _ = S i * (star (S i) * S i) * star (S i) := by simp only [mul_assoc]
      _ = _ := by rw [h, mul_one]
  · exact True.intro

omit [NormOneClass A] [CStarRing A] [NormedAlgebra ℝ A] [StarModule ℝ A] in
theorem extend_iter_projection (hS : ChildRelations S) (n : ℕ) (X : A)
    (hX : X * X = X) (hXs : star X = X) :
    let Y := (extend S)^[n] X
    Y * Y = Y ∧ star Y = Y := by
  induction n with
  | zero => exact ⟨hX, hXs⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ⟨by rw [← extend_mul S hS, ih.1], by rw [extend_star S, ih.2]⟩

theorem extend_preserves_limit (hq : 2 ≤ q) (hS : ChildRelations S)
    (P : A →ₗ[𝕜] A) (hP : ∀ u v, P (monomial S u v) = moment (q := q) u v • (1 : A))
    {X : A} (hX : X ∈ wordSpan (𝕜 := 𝕜) S) : P (extend S X) = P X := by
  have hq₀ : q ≠ 0 := by omega
  have ht := tendsto_wordSpan S hq hS P hP (extend_mem_wordSpan S X hX)
  have ht' := tendsto_wordSpan S hq hS P hP hX
  rw [← tendsto_add_atTop_iff_nat 1] at ht
  simp only [Function.iterate_succ_apply, transfer_extend S hq₀ hS] at ht
  exact tendsto_nhds_unique ht ht'

omit [StarModule ℝ A] in
theorem norm_word_projection_error_lower (hq : 2 ≤ q) (hS : ChildRelations S) (i : Fin q) :
    1 - (q : ℝ)⁻¹ ≤ ‖monomial S [i] [i] - (q : ℝ)⁻¹ • (1 : A)‖ := by
  let Q : A := monomial S [i] [i]
  have hi := hS i i
  simp only [↓reduceIte] at hi
  have ht : star (S i) * (Q - (q : ℝ)⁻¹ • (1 : A)) * S i = (1 - (q : ℝ)⁻¹) • (1 : A) := by
    have hh : star (S i) * Q * S i = 1 := by
      change star (S i) * monomial S [i] [i] * S i = 1
      simp only [monomial, word, mul_one]
      calc
        _ = (star (S i) * S i) * (star (S i) * S i) := by simp only [mul_assoc]
        _ = _ := by rw [hi, one_mul]
    rw [mul_sub, sub_mul, hh, mul_smul_comm, smul_mul_assoc, mul_one, hi, sub_smul, one_smul]
  have hr : 0 ≤ 1 - (q : ℝ)⁻¹ := by
    have hh : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hh).le
  calc
    _ = ‖star (S i) * (Q - (q : ℝ)⁻¹ • (1 : A)) * S i‖ := by
      rw [ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_one, mul_one]
    _ ≤ ‖star (S i) * (Q - (q : ℝ)⁻¹ • (1 : A))‖ * ‖S i‖ := norm_mul_le _ _
    _ = ‖star (S i) * (Q - (q : ℝ)⁻¹ • (1 : A))‖ := by rw [norm_child S hS, mul_one]
    _ ≤ ‖star (S i)‖ * ‖Q - (q : ℝ)⁻¹ • (1 : A)‖ := norm_mul_le _ _
    _ = _ := by rw [norm_star, norm_child S hS, one_mul]

theorem nonuniform_witness (hq : 2 ≤ q) (hS : ChildRelations S)
    (P : A →ₗ[𝕜] A) (hP : ∀ u v, P (monomial S u v) = moment (q := q) u v • (1 : A))
    (i : Fin q) (n : ℕ) :
    ∃ X ∈ wordSpan (𝕜 := 𝕜) S, ‖X‖ ≤ 1 ∧
      1 - (q : ℝ)⁻¹ ≤ ‖(transfer S)^[n] X - P X‖ := by
  let Q : A := monomial S [i] [i]
  have hQ : Q ∈ wordSpan (𝕜 := 𝕜) S := Submodule.subset_span ⟨([i],[i]),rfl⟩
  have hq₀ : q ≠ 0 := by omega
  have hp := word_projection S hS i
  refine ⟨(extend S)^[n] Q, extend_iter_mem_wordSpan S n _ hQ,
    norm_idempotent_le_one _ (extend_iter_projection S hS n Q hp.1 hp.2).1
      (extend_iter_projection S hS n Q hp.1 hp.2).2, ?_⟩
  have hφ : ∀ k, P ((extend S)^[k] Q) = (q : ℝ)⁻¹ • (1 : A) := by
    intro k
    induction k with
    | zero =>
      rw [Function.iterate_zero_apply, show Q = monomial S [i] [i] from rfl, hP]
      simp only [moment, ↓reduceIte, List.length_cons, List.length_nil, Nat.zero_add, pow_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply',
        extend_preserves_limit S hq hS P hP (extend_iter_mem_wordSpan S k _ hQ), ih]
  rw [transfer_iter_extend_iter S hq₀ hS, hφ]
  exact norm_word_projection_error_lower S hq hS i

end Closure
end CNNA.CL89
