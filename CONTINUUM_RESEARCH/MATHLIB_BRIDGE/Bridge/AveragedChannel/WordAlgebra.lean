import Bridge.AveragedChannel.Closure
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/WordAlgebra.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.WordAlgebra.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped BigOperators
namespace CNNA.CL89
section WordAlgebra

variable {A : Type*} [NormedRing A] [StarRing A]
variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 A] [Star 𝕜] [StarModule 𝕜 A]
variable {q : ℕ} (S : Fin q → A)

theorem monomial_star (u v : List (Fin q)) :
    star (monomial S u v) = monomial S v u := by
  simp only [monomial, star_mul, star_star]

theorem monomial_mul_cases (hS : ChildRelations S) (u v w t : List (Fin q)) :
    monomial S u v * monomial S w t = 0 ∨
      ∃ s r : List (Fin q), monomial S u v * monomial S w t = monomial S s r := by
  induction v generalizing w with
  | nil =>
    right
    refine ⟨u ++ w, t, ?_⟩
    simp only [monomial, word, star_one, mul_one, word_append, mul_assoc]
  | cons i v ih =>
    cases w with
    | nil =>
      right
      refine ⟨u, t ++ (i :: v), ?_⟩
      simp only [monomial, word_append, word, star_mul, one_mul, mul_assoc]
    | cons j w =>
      have he : monomial S u (i :: v) * monomial S (j :: w) t =
          word S u * star (word S v) * (star (S i) * S j) * word S w * star (word S t) := by
        simp only [monomial, word, star_mul, mul_assoc]
      rw [he, hS i j]
      by_cases hij : i = j
      · rw [ite_eq_left hij, mul_one]
        have hh : word S u * star (word S v) * word S w * star (word S t) =
            monomial S u v * monomial S w t := by simp only [monomial, mul_assoc]
        rw [hh]
        exact ih w
      · rw [ite_eq_right hij, mul_zero, zero_mul, zero_mul]
        exact Or.inl rfl

omit [Star 𝕜] [StarModule 𝕜 A] in
theorem wordSpan_mul (hS : ChildRelations S) {X Y : A}
    (hX : X ∈ wordSpan (𝕜 := 𝕜) S) (hY : Y ∈ wordSpan (𝕜 := 𝕜) S) :
    X * Y ∈ wordSpan (𝕜 := 𝕜) S := by
  refine Submodule.span_induction (p := fun x _ => x * Y ∈ wordSpan (𝕜 := 𝕜) S)
    ?_ ?_ ?_ ?_ hX
  · intro x hx
    obtain ⟨⟨u,v⟩, rfl⟩ := hx
    refine Submodule.span_induction (p := fun y _ => monomial S u v * y ∈ wordSpan (𝕜 := 𝕜) S)
      ?_ ?_ ?_ ?_ hY
    · intro y hy
      obtain ⟨⟨w,t⟩,rfl⟩ := hy
      rcases monomial_mul_cases S hS u v w t with h | ⟨s,r,h⟩
      · rw [h]
        exact Submodule.zero_mem _
      · rw [h]
        exact Submodule.subset_span ⟨(s,r),rfl⟩
    · rw [mul_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    · intro t x _ hx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hx
  · rw [zero_mul]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [add_mul]
    exact Submodule.add_mem _ hx hy
  · intro t x _ hx
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ hx

theorem wordSpan_star {X : A} (hX : X ∈ wordSpan (𝕜 := 𝕜) S) :
    star X ∈ wordSpan (𝕜 := 𝕜) S := by
  refine Submodule.span_induction (p := fun x _ => star x ∈ wordSpan (𝕜 := 𝕜) S)
    ?_ ?_ ?_ ?_ hX
  · intro x hx
    obtain ⟨⟨u,v⟩,rfl⟩ := hx
    rw [monomial_star]
    exact Submodule.subset_span ⟨(v,u),rfl⟩
  · rw [star_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [star_add]
    exact Submodule.add_mem _ hx hy
  · intro t x _ hx
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

omit [Star 𝕜] [StarModule 𝕜 A] in
theorem wordSpan_one : (1 : A) ∈ wordSpan (𝕜 := 𝕜) S := by
  apply Submodule.subset_span
  exact ⟨([],[]), by
    change monomial S [] [] = 1
    simp only [monomial, word, star_one, one_mul]⟩

omit [Star 𝕜] [StarModule 𝕜 A] in
theorem wordSpan_child (i : Fin q) : S i ∈ wordSpan (𝕜 := 𝕜) S := by
  apply Submodule.subset_span
  exact ⟨([i],[]), by simp only [monomial, word, mul_one, star_one]⟩

end WordAlgebra
end CNNA.CL89
