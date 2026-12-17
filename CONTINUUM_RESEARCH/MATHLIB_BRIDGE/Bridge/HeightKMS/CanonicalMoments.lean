import Bridge.HeightKMS.KMSCutBound
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
-- CL-25 (claim 0798d1711b6a46518f121147d14d4d25): accepted candidate file candidates/CL-25/0798d1711b6a46518f121147d14d4d25/CanonicalMoments.lean, body verbatim; integrated as comparison module Bridge.HeightKMS.CanonicalMoments.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open scoped BigOperators
namespace CNNAComparison.CL25

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
variable {I : Type*} [DecidableEq I]

noncomputable section

theorem State.null_left (φ : State A) (hs : ∀ a, φ.eval (star a) = φ.eval a)
        (x y : A) (hx : φ.eval (star x * x) = 0) : φ.eval (star x * y) = 0 := by
    let a := φ.eval (star x * y)
    let b := φ.eval (star y * y)
    have hsym : φ.eval (star y * x) = a := by
        simpa only [a, star_mul, star_star] using hs (star x * y)
    by_contra hn
    have ha : a ≠ 0 := hn
    let r : ℝ := (-1-b)/(2*a)
    have hp := φ.positive (r • x + y)
    simp only [star_add, star_smul, star_trivial, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
        map_add, LinearMap.map_smul, smul_eq_mul, hx, mul_zero, zero_add, hsym] at hp
    have hr : r*a + r*a + b = -1 := by
        dsimp only [r]
        field_simp [ha]
        ring
    linarith

def words (L : Finset I) : ℕ → Finset (List I)
    | 0 => {[]}
    | n+1 => (L ×ˢ words L n).map ⟨fun p => p.1 :: p.2, by
        intro a b h
        exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

omit [DecidableEq I] in
theorem mem_words_iff (L : Finset I) (n : ℕ) (u : List I) :
        u ∈ words L n ↔ u.length = n ∧ ∀ x ∈ u, x ∈ L := by
    induction n generalizing u with
    | zero =>
        cases u <;> simp [words]
    | succ n ih =>
        cases u with
        | nil =>
            simp [words]
        | cons i u =>
            constructor
            · intro hu
              obtain ⟨⟨c, l⟩, hl, hcl⟩ := Finset.mem_map.mp hu
              change c::l = i::u at hcl
              obtain ⟨rfl, rfl⟩ := List.cons.inj hcl
              obtain ⟨hi, hu⟩ := Finset.mem_product.mp hl
              obtain ⟨hlen, hlabels⟩ := (ih _).mp hu
              exact ⟨congrArg Nat.succ hlen, fun x hx => (List.mem_cons.mp hx).elim
                  (fun h => h ▸ hi) (hlabels x)⟩
            · rintro ⟨hlen, hall⟩
              have hi := hall i List.mem_cons_self
              have hu := (ih u).mpr ⟨Nat.succ.inj hlen,
                  fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩
              exact Finset.mem_map.mpr ⟨(i,u), Finset.mem_product.mpr ⟨hi, hu⟩, rfl⟩

omit [DecidableEq I] in
theorem card_words (L : Finset I) (n : ℕ) : (words L n).card = L.card^n := by
    induction n with
    | zero => simp [words]
    | succ n ih => simp only [words, Finset.card_map, Finset.card_product, ih, pow_succ']

def childWord (S : I → A) : List I → A
    | [] => 1
    | c :: l => S c * childWord S l

def ChildOrthogonal (S : I → A) :=
    ∀ i j, star (S i) * S j = if i = j then 1 else 0

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem childWord_orthogonal (S : I → A) (hS : ChildOrthogonal S) {u v : List I}
        (h : u.length = v.length) :
        star (childWord S u) * childWord S v = if u = v then 1 else 0 := by
    induction u generalizing v with
    | nil =>
        cases v with
        | nil => simp only [childWord, star_one, mul_one, ite_true]
        | cons i v => simp at h
    | cons i u ih =>
        cases v with
        | nil => simp at h
        | cons j v =>
            have h' : u.length = v.length := Nat.succ.inj h
            have heq : star (childWord S (i :: u)) * childWord S (j :: v)
                = star (childWord S u) * (star (S i) * S j) * childWord S v := by
                simp only [childWord, star_mul, mul_assoc]
            rw [heq, hS]
            by_cases hij : i = j
            · subst j
              simp only [ite_true, mul_one, ih h', List.cons.injEq, true_and]
            · simp only [mul_zero, zero_mul, List.cons.injEq, hij, false_and,
                ite_false]

omit [StarRing A] [Algebra ℝ A] [StarModule ℝ A] [DecidableEq I] in
theorem sum_pow_words (S : I → A) (L : Finset I) (n : ℕ) :
        (∑ i ∈ L, S i)^n = ∑ u ∈ words L n, childWord S u := by
    induction n with
    | zero => simp only [words, pow_zero, Finset.sum_singleton, childWord]
    | succ n ih =>
        rw [pow_succ', ih, Finset.sum_mul, words, Finset.sum_map, Finset.sum_product]
        simp only [Finset.mul_sum]
        rfl

def levelSupport (S : I → A) (Q : Finset I) (n : ℕ) :=
    ∑ u ∈ words Q n, childWord S u * star (childWord S u)

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem levelSupport_apply (S : I → A) (hS : ChildOrthogonal S) (Q : Finset I) (n : ℕ)
        (u : List I) (hu : u.length = n) :
        levelSupport S Q n * childWord S u = if u ∈ words Q n then childWord S u else 0 := by
    classical
    rw [levelSupport, Finset.sum_mul]
    trans ∑ v ∈ words Q n, if v = u then childWord S v else 0
    · apply Finset.sum_congr rfl
      intro v hv
      have hv' := ((mem_words_iff Q n v).mp hv).1
      rw [mul_assoc, childWord_orthogonal S hS (hv'.trans hu.symm)]
      split <;> simp
    · by_cases hm : u ∈ words Q n
      · rw [ite_eq_left hm, Finset.sum_ite_eq_of_mem' _ _ _ hm]
      · rw [ite_eq_right hm]
        apply Finset.sum_eq_zero
        intro v hv
        have hvu : v ≠ u := fun e => hm (e ▸ hv)
        rw [ite_eq_right hvu]

omit [Algebra ℝ A] [StarModule ℝ A] [DecidableEq I] in
theorem levelSupport_star (S : I → A) (Q : Finset I) (n : ℕ) :
        star (levelSupport S Q n) = levelSupport S Q n := by
    simp only [levelSupport, star_sum, star_mul, star_star]

omit [Algebra ℝ A] [StarModule ℝ A] in
theorem levelSupport_sq (S : I → A) (hS : ChildOrthogonal S) (Q : Finset I) (n : ℕ) :
        levelSupport S Q n * levelSupport S Q n = levelSupport S Q n := by
    conv_lhs => arg 2; rw [levelSupport]
    rw [Finset.mul_sum]
    change _ = ∑ u ∈ words Q n, _
    apply Finset.sum_congr rfl
    intro u hu
    rw [← mul_assoc, levelSupport_apply S hS _ _ _ ((mem_words_iff Q n u).mp hu).1, ite_eq_left hu]

def CanonicalRestrictedMoments (φ : State A) (S : I → A) (Q : Finset I) :=
    ∀ u v : List I, u ∈ words Q u.length → v ∈ words Q v.length →
        φ.eval (childWord S u * star (childWord S v)) =
            if u = v then ((Q.card : ℝ)⁻¹)^u.length else 0

omit [StarModule ℝ A] in
theorem levelSupport_saturated (φ : State A) (S : I → A) (Q : Finset I)
        (hQ : Q.Nonempty) (hφ : CanonicalRestrictedMoments φ S Q) (n : ℕ) :
        φ.eval (levelSupport S Q n) = 1 := by
    rw [levelSupport, map_sum]
    trans ∑ u ∈ words Q n, ((Q.card : ℝ)⁻¹)^n
    · apply Finset.sum_congr rfl
      intro u hu
      have hl := ((mem_words_iff Q n u).mp hu).1
      have hm : u ∈ words Q u.length := by rwa [hl]
      rw [hφ u u hm hm, ite_eq_left rfl, hl]
    · simp only [Finset.sum_const, nsmul_eq_mul, card_words, Nat.cast_pow, ← mul_pow]
      rw [mul_inv_cancel₀ (by exact_mod_cast hQ.card_pos.ne'), one_pow]

theorem excluded_word_zero (φ : State A) (hs : ∀ a, φ.eval (star a) = φ.eval a)
        (S : I → A) (hS : ChildOrthogonal S) (Q : Finset I)
        (hQ : Q.Nonempty) (hφ : CanonicalRestrictedMoments φ S Q)
        (u v : List I) (hu : u ∉ words Q u.length) :
        φ.eval (childWord S u * star (childWord S v)) = 0 := by
    let R := levelSupport S Q u.length
    let D : A := 1 - R
    have hD : star D = D := by simp only [D, R, star_sub, star_one, levelSupport_star]
    have hD2 : D * D = D := by
      simp only [D, R, mul_sub, sub_mul, one_mul, mul_one, levelSupport_sq S hS, sub_self, sub_zero]
    have hn : φ.eval (star D * D) = 0 := by
        rw [hD, hD2]
        dsimp only [D, R]
        rw [map_sub, φ.one, levelSupport_saturated φ S Q hQ hφ, sub_self]
    have hh := φ.null_left hs D (childWord S u * star (childWord S v)) hn
    rw [hD, ← mul_assoc] at hh
    dsimp only [D, R] at hh
    rw [sub_mul, one_mul, levelSupport_apply S hS Q _ u rfl, ite_eq_right hu, sub_zero] at hh
    exact hh

theorem extended_word_moment (φ : State A) (hs : ∀ a, φ.eval (star a) = φ.eval a)
        (S : I → A) (hS : ChildOrthogonal S) (Q : Finset I)
        (hQ : Q.Nonempty) (hφ : CanonicalRestrictedMoments φ S Q) (u v : List I) :
        φ.eval (childWord S u * star (childWord S v)) =
            if u = v ∧ u ∈ words Q u.length then ((Q.card : ℝ)⁻¹)^u.length else 0 := by
    classical
    by_cases hu : u ∈ words Q u.length
    · by_cases hv : v ∈ words Q v.length
      · simpa only [hu, and_true] using hφ u v hu hv
      · have hne : ¬ (u = v ∧ u ∈ words Q u.length) := fun h => hv (h.1 ▸ h.2)
        rw [ite_eq_right hne]
        have hn := excluded_word_zero φ hs S hS Q hQ hφ v u hv
        rw [← hs (childWord S u * star (childWord S v)), star_mul, star_star]
        exact hn
    · rw [ite_eq_right (fun h => hu h.2)]
      exact excluded_word_zero φ hs S hS Q hQ hφ u v hu

theorem full_branch_sum_moment (φ : State A) (hs : ∀ a, φ.eval (star a) = φ.eval a)
        (S : I → A) (hS : ChildOrthogonal S) (Q M : Finset I)
        (hQ : Q.Nonempty) (hQM : Q ⊆ M) (hφ : CanonicalRestrictedMoments φ S Q)
        (i j : ℕ) :
        φ.eval ((∑ c ∈ M, S c)^i * (star (∑ c ∈ M, S c))^j) = if i = j then 1 else 0 := by
    classical
    rw [← star_pow, sum_pow_words S M i, sum_pow_words S M j]
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum, map_sum,
        extended_word_moment φ hs S hS Q hQ hφ]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hinc : words Q i ⊆ words M i := by
        intro u hu
        obtain ⟨hl, hm⟩ := (mem_words_iff Q i u).mp hu
        exact (mem_words_iff M i u).mpr ⟨hl, fun c hc => hQM (hm c hc)⟩
      trans ∑ u ∈ words M i, if u ∈ words Q i then ((Q.card : ℝ)⁻¹)^i else 0
      · apply Finset.sum_congr rfl
        intro u hu
        have hl := ((mem_words_iff M i u).mp hu).1
        trans ∑ v ∈ words M i, if v = u then
            (if u ∈ words Q i then ((Q.card : ℝ)⁻¹)^i else 0) else 0
        · apply Finset.sum_congr rfl
          intro v hv
          by_cases hvu : v = u
          · subst v
            simp only [hl, true_and, ite_true]
          · simp only [hvu, false_and, ite_false]
        · exact Finset.sum_ite_eq_of_mem' _ _ _ hu
      · rw [← Finset.sum_subset hinc (fun u _ hu => ite_eq_right hu)]
        trans ∑ _u ∈ words Q i, ((Q.card : ℝ)⁻¹)^i
        · exact Finset.sum_congr rfl fun u hu => ite_eq_left hu
        · simp only [Finset.sum_const, nsmul_eq_mul, card_words, Nat.cast_pow, ← mul_pow]
          rw [mul_inv_cancel₀ (by exact_mod_cast hQ.card_pos.ne'), one_pow]
    · rw [ite_eq_right hij]
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      have hl := ((mem_words_iff M j u).mp hu).1
      have hr := ((mem_words_iff M i v).mp hv).1
      have hn : ¬ (v = u ∧ v ∈ words Q v.length) := by
        intro h
        apply hij
        rw [← hr, ← hl, h.1]
      exact ite_eq_right hn

theorem canonical_implies_normalized_moments (φ : State A) (hs : ∀ a, φ.eval (star a) = φ.eval a)
        (S : I → A) (hS : ChildOrthogonal S) (Q M : Finset I)
        (hQ : Q.Nonempty) (hQM : Q ⊆ M) (hφ : CanonicalRestrictedMoments φ S Q)
        (r : ℝ) : DiagonalMoments φ (r • (∑ c ∈ M, S c)) (r*r) := by
    intro i j
    simp only [star_smul, star_trivial, smul_pow, smul_mul_assoc, mul_smul_comm,
        LinearMap.map_smul, smul_eq_mul, full_branch_sum_moment φ hs S hS Q M hQ hQM hφ]
    by_cases h : i = j
    · subst j
      simp only [ite_true, mul_one, mul_pow]
    · simp only [ite_eq_right h, mul_zero]

end
end CNNAComparison.CL25

#print axioms CNNAComparison.CL25.State.null_left
#print axioms CNNAComparison.CL25.childWord_orthogonal

#print axioms CNNAComparison.CL25.excluded_word_zero
#print axioms CNNAComparison.CL25.canonical_implies_normalized_moments
