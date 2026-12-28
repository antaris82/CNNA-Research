import TreeAnalysis.DyadicPrecision
import Phase3_0201.FoilO4GlobalClock
import Phase3_0201.FoilO6LateralLadder

open CSR CRing TField TOField
namespace LocalStar.Rootless.FiniteCountEmbedding

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar

def ceilingWithin (x : Q) : TreeN → TreeN
  | [] => o
  | _ :: m => if x ≤ natCast m then ceilingWithin x m else s m

theorem ceilingWithin_spec (x : Q) (m : TreeN) (hm : x ≤ natCast m) :
    x ≤ natCast (ceilingWithin x m) ∧
      ∀ j, TreeN.PathLT j (ceilingWithin x m) → natCast j < x := by
  induction m with
  | nil =>
      exact ⟨hm, fun j hj => False.elim (TreeN.not_lt_zero j hj)⟩
  | cons c m ih =>
      cases c
      by_cases h : x ≤ natCast m
      · rw [ceilingWithin, ite_eq_left h]
        exact ih h
      · rw [ceilingWithin, ite_eq_right h]
        exact ⟨hm, fun j hj => TOField.lt_of_le_of_lt (TOField.natCast_le (TreeN.le_of_lt_succ hj)) h⟩

def ceiling (x : Q) : TreeN := ceilingWithin x (TOField.archBound x)

theorem ceiling_spec (x : Q) :
    x ≤ natCast (ceiling x) ∧ ∀ j, TreeN.PathLT j (ceiling x) → natCast j < x :=
  ceilingWithin_spec x _ (TOField.le_archBound x)

theorem ceiling_strict_upper (x : Q) (hx : 𝟘 < x) : natCast (ceiling x) < x + 𝟙 := by
  have hc := ceiling_spec x
  cases h : ceiling x with
  | nil =>
      rw [h] at hc
      exact False.elim (hx hc.1)
  | cons c j =>
      cases c
      rw [h] at hc
      have hh := TOField.add_lt_add_right (𝟙 : Q) (hc.2 j (TreeN.lt_succ_self j))
      change 𝟙 + natCast j < x + 𝟙
      rw [add_comm (𝟙 : Q) (natCast j)]
      exact hh

theorem ceiling_of_path (j : TreeN) : ceiling (natCast (K := Q) j) = j := by
  rcases TreeN.lt_or_eq_or_gt (ceiling (natCast (K := Q) j)) j with h | h | h
  · exact False.elim ((TOField.natCast_lt h) (ceiling_spec (natCast j)).1)
  · exact h
  · exact False.elim (((ceiling_spec (natCast (K := Q) j)).2 j h) (TOField.le_refl _))

def roundedArity (P e : Q) : TreeN := ceiling (P * inv e)

def ratio (P e : Q) : Q := P * inv (natCast (roundedArity P e))

private theorem ratio_exact_factor (P e q : Q) (he : e ≠ 𝟘) (hq : q ≠ 𝟘) :
    e + -(P * inv q) = (e * (q + -(P * inv e))) * inv q := by
  have h : e * (P * inv e) = P := by
    rw [← mul_assoc, mul_comm e P, mul_assoc P, mul_inv_cancel' he, mul_one]
  rw [mul_sub, sub_mul, mul_assoc e q, mul_inv_cancel' hq, mul_one, h]

theorem ratio_le_target (P e : Q) (hP : 𝟘 < P) (he : 𝟘 < e) :
    ratio P e ≤ e := by
  let x := P * inv e
  let q : Q := natCast (roundedArity P e)
  have hx : 𝟘 < x := TOField.mul_pos hP (TOField.inv_pos he)
  have hceil : x ≤ q := (ceiling_spec x).1
  have hq : 𝟘 < q := TOField.lt_of_lt_of_le hx hceil
  have h := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt he) hceil
  change (P * inv e)*e ≤ q*e at h
  rw [mul_assoc P, inv_mul_cancel' (TOField.ne_of_lt he).symm, mul_one, mul_comm q] at h
  have hh := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hq)) h
  rw [mul_assoc e, mul_inv_cancel' (TOField.ne_of_lt hq).symm, mul_one] at hh
  exact hh

theorem ratio_error (P e : Q) (hP : 𝟘 < P) (he : 𝟘 < e) :
    e + -ratio P e ≤ (e*e) * inv P := by
  let x := P * inv e
  let q : Q := natCast (roundedArity P e)
  have hx : 𝟘 < x := TOField.mul_pos hP (TOField.inv_pos he)
  have hceil : x ≤ q := (ceiling_spec x).1
  have hq : 𝟘 < q := TOField.lt_of_lt_of_le hx hceil
  have he' := (TOField.ne_of_lt he).symm
  have hP' := (TOField.ne_of_lt hP).symm
  have hq' := (TOField.ne_of_lt hq).symm
  have hd := TOField.add_le_add_right (-x) (TOField.le_of_lt (ceiling_strict_upper x hx))
  rw [add_comm x, add_assoc, add_neg_cancel, add_zero] at hd
  have hh := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hq))
    (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt he) hd)
  rw [mul_one] at hh
  have hi := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt he) (TOField.inv_le_inv hx hceil)
  change e * inv q ≤ e * inv (P * inv e) at hi
  rw [inv_mul_distrib hP' (TOField.inv_ne_zero he'), inv_inv' he',
    mul_comm (inv P) e, ← mul_assoc] at hi
  change e + -(P * inv q) ≤ _
  rw [ratio_exact_factor P e q he' hq']
  exact TOField.le_trans hh hi

theorem growing_window_rate (n e : Q) (hn : 𝟘 < n) (he : 𝟘 < e) (hw : e*e ≤ n) :
    ratio (n*n) e ≤ e ∧ e + -ratio (n*n) e ≤ inv n := by
  have hp := TOField.mul_pos hn hn
  have h := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hp)) hw
  have hn' := (TOField.ne_of_lt hn).symm
  rw [inv_mul_distrib hn' hn', ← mul_assoc n, mul_inv_cancel' hn', one_mul] at h
  have hh := ratio_error (n*n) e hp he
  rw [inv_mul_distrib hn' hn'] at hh
  exact ⟨ratio_le_target _ _ hp he, TOField.le_trans hh h⟩

theorem rounded_is_admitted (P e : Q) (he : 𝟘 < e) (hep : e < P) :
    TreeN.PathLT TreeN.one (roundedArity P e) := by
  have hx := TOField.mul_lt_mul_of_pos_left (TOField.inv_pos he) hep
  rw [mul_comm (inv e) e, mul_inv_cancel' (TOField.ne_of_lt he).symm, mul_comm (inv e) P] at hx
  have hq : (𝟙 : Q) < natCast (roundedArity P e) :=
    TOField.lt_of_lt_of_le hx (ceiling_spec (P * inv e)).1
  rcases TreeN.le_or_lt (roundedArity P e) TreeN.one with hl | hr
  · have hh := TOField.natCast_le (K := Q) hl
    rw [natCast_one] at hh
    exact False.elim (hq hh)
  · exact hr

theorem actual_arity_choice (P e : Q) (he : 𝟘 < e) (hep : e < P) :
    ∃ b : TreeN, r248Arity b = roundedArity P e ∧
      P * inv (natCast (r248Arity b)) ≤ e ∧
      e + -(P * inv (natCast (r248Arity b))) ≤ e*e*inv P := by
  have hl := TreeN.succ_le_of_lt (rounded_is_admitted P e he hep)
  obtain ⟨b,hb⟩ := TreeN.exists_of_le hl
  have hr : r248Arity b = roundedArity P e := hb.symm
  refine ⟨b, hr, ?_, ?_⟩
  · rw [hr]
    exact ratio_le_target P e (TOField.lt_trans he hep) he
  · rw [hr]
    exact ratio_error P e (TOField.lt_trans he hep) he

theorem ratio_best_from_below (P e : Q) (hP : 𝟘 < P) (he : 𝟘 < e)
    (j : TreeN) (hj : TreeN.PathLT o j)
    (hunder : P * inv (natCast j) ≤ e) : P * inv (natCast j) ≤ ratio P e := by
  let x := P * inv e
  let q := roundedArity P e
  have hx : 𝟘 < x := TOField.mul_pos hP (TOField.inv_pos he)
  have hc : x ≤ natCast q := (ceiling_spec x).1
  have hq : (𝟘 : Q) < natCast q := TOField.lt_of_lt_of_le hx hc
  have hcast : (𝟘 : Q) < natCast j := TOField.natCast_pos hj
  have h₀ := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt hcast) hunder
  rw [mul_assoc P, inv_mul_cancel' (TOField.ne_of_lt hcast).symm, mul_one] at h₀
  have h₁ := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos he)) h₀
  rw [mul_comm e (natCast j), mul_assoc, mul_inv_cancel' (TOField.ne_of_lt he).symm, mul_one] at h₁
  have hqj : TreeN.PathLE q j := by
    rcases TreeN.le_or_lt q j with hh | hh
    · exact hh
    · exact False.elim (((ceiling_spec x).2 j hh) h₁)
  exact TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hP)
    (TOField.inv_le_inv hq (TOField.natCast_le hqj))

theorem growing_window_arity_squared (n e : Q) (hn : 𝟘 < n) (he : 𝟘 < e) (hw : e*e ≤ n) :
    n*n*n ≤ natCast (roundedArity (n*n) e) * natCast (roundedArity (n*n) e) := by
  let q : Q := natCast (roundedArity (n*n) e)
  have hq : (𝟘 : Q) ≤ q := TOField.natCast_nonneg _
  have hp := TOField.mul_pos hn hn
  have hx : n*n*inv e ≤ q := (ceiling_spec (n*n*inv e)).1
  have h₁ := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt he) hx
  rw [mul_comm e (n*n*inv e), mul_assoc (n*n), inv_mul_cancel' (TOField.ne_of_lt he).symm, mul_one] at h₁
  have h₂ := TOField.mul_le_mul (TOField.le_of_lt hp) h₁ (TOField.le_of_lt hp) h₁
  have hsq : (e*q)*(e*q) = (e*e)*(q*q) := by
    rw [mul_assoc e q, ← mul_assoc q e q, mul_comm q e, mul_assoc e q q, ← mul_assoc]
  rw [hsq] at h₂
  have h₃ := TOField.le_trans h₂ (TOField.mul_le_mul_of_nonneg_right (TOField.mul_nonneg hq hq) hw)
  have h₄ := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.inv_pos hn)) h₃
  have hleft : inv n * (n*n*(n*n)) = n*n*n := by
    rw [← mul_assoc, ← mul_assoc (inv n) n n, inv_mul_cancel' (TOField.ne_of_lt hn).symm,
      one_mul, ← mul_assoc]
  rw [hleft, ← mul_assoc, inv_mul_cancel' (TOField.ne_of_lt hn).symm, one_mul] at h₄
  exact h₄

theorem actual_growing_window (n e : Q) (hn : 𝟘 < n) (he : 𝟘 < e)
    (hep : e < n*n) (hw : e*e ≤ n) :
    ∃ b : TreeN, r248Arity b = roundedArity (n*n) e ∧
      (n*n)*inv (natCast (r248Arity b)) ≤ e ∧
      e + -((n*n)*inv (natCast (r248Arity b))) ≤ inv n ∧
      n*n*n ≤ natCast (r248Arity b) * natCast (r248Arity b) := by
  obtain ⟨b,hb,_,_⟩ := actual_arity_choice (n*n) e he hep
  refine ⟨b,hb,?_,?_,?_⟩
  · rw [hb]
    exact (growing_window_rate n e hn he hw).1
  · rw [hb]
    exact (growing_window_rate n e hn he hw).2
  · rw [hb]
    exact growing_window_arity_squared n e hn he hw
theorem window_target_below_reference (n e : Q) (hn : 𝟙 < n) (hw : e*e ≤ n) : e < n*n := by
  intro h
  have hn₀ := TOField.lt_trans (TOField.zero_lt_one (K := Q)) hn
  have hnn := TOField.mul_pos hn₀ hn₀
  have h₁ := TOField.mul_lt_mul_of_pos_left hn₀ hn
  rw [mul_one] at h₁
  have h₂ : (𝟙 : Q) < n*n := TOField.lt_trans hn h₁
  have h₃ := TOField.mul_lt_mul_of_pos_left hnn h₂
  rw [mul_one] at h₃
  have h₄ := TOField.mul_le_mul (TOField.le_of_lt hnn) h (TOField.le_of_lt hnn) h
  exact (TOField.lt_trans h₁ h₃) (TOField.le_trans h₄ hw)

def rescaledCount (n : Q) (j : TreeN) : Q := natCast j * inv (n*n*n)

theorem rescaled_count_agrees_with_O6 (n : Q) (j : TreeN) :
    TreeR.ofQ (rescaledCount n j) = ffO6LadderCount j * TreeR.ofQ (inv (n*n*n)) := by
  unfold rescaledCount ffO6LadderCount
  rw [TreeR.ofQ_mul]

theorem actual_rescaled_count_window (n : Q) (j : TreeN) (hn : 𝟙 < n)
    (hj : TreeN.PathLT o j) (hw : rescaledCount n j * rescaledCount n j ≤ n) :
    ∃ b : TreeN, r248Arity b = roundedArity (n*n) (rescaledCount n j) ∧
      (n*n)*inv (natCast (r248Arity b)) ≤ rescaledCount n j ∧
      rescaledCount n j + -((n*n)*inv (natCast (r248Arity b))) ≤ inv n ∧
      n*n*n ≤ natCast (r248Arity b) * natCast (r248Arity b) := by
  have hn₀ := TOField.lt_trans (TOField.zero_lt_one (K := Q)) hn
  have hj₀ : 𝟘 < rescaledCount n j := TOField.mul_pos (TOField.natCast_pos hj)
    (TOField.inv_pos (TOField.mul_pos (TOField.mul_pos hn₀ hn₀) hn₀))
  exact actual_growing_window n _ hn₀ hj₀ (window_target_below_reference n _ hn hw) hw
end LocalStar.Rootless.FiniteCountEmbedding
#print axioms LocalStar.Rootless.FiniteCountEmbedding.ceilingWithin_spec
#print axioms LocalStar.Rootless.FiniteCountEmbedding.ceiling_spec
#print axioms LocalStar.Rootless.FiniteCountEmbedding.ceiling_strict_upper
#print axioms LocalStar.Rootless.FiniteCountEmbedding.ceiling_of_path
#print axioms LocalStar.Rootless.FiniteCountEmbedding.ratio_le_target
#print axioms LocalStar.Rootless.FiniteCountEmbedding.ratio_error
#print axioms LocalStar.Rootless.FiniteCountEmbedding.growing_window_rate
#print axioms LocalStar.Rootless.FiniteCountEmbedding.rounded_is_admitted
#print axioms LocalStar.Rootless.FiniteCountEmbedding.actual_arity_choice
#print axioms LocalStar.Rootless.FiniteCountEmbedding.ratio_best_from_below
#print axioms LocalStar.Rootless.FiniteCountEmbedding.growing_window_arity_squared
#print axioms LocalStar.Rootless.FiniteCountEmbedding.actual_growing_window
#print axioms LocalStar.Rootless.FiniteCountEmbedding.window_target_below_reference
#print axioms LocalStar.Rootless.FiniteCountEmbedding.rescaled_count_agrees_with_O6
#print axioms LocalStar.Rootless.FiniteCountEmbedding.actual_rescaled_count_window
