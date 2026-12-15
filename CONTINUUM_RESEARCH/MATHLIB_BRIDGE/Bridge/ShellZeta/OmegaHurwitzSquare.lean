import Bridge.ShellZeta.NativeScalarLimit
import Phase3_0091.HurwitzBounds
import Mathlib.NumberTheory.ZetaValues
-- CL-87 (claim 204402775e494565ad753adf46d0447f): accepted candidate OmegaHurwitzSquare.lean, body verbatim; integrated as comparison module Bridge.ShellZeta.OmegaHurwitzSquare.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.ShellZeta

open LocalStar LocalStar.Rootless Filter Topology
open scoped BigOperators

noncomputable section

def hurwitzSquare (a : ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + (a : ℝ)) ^ 2

theorem hurwitz_square_hasSum (a : ℕ) :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ)+(a : ℝ))^2) (hurwitzSquare a) := by
  have hs := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)^2) a).2 hasSum_zeta_two.summable
  exact (show Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ)+(a : ℝ))^2) by
    simpa only [Nat.cast_add] using hs).hasSum

theorem real_inverse_square_term (b i : TreeN) :
    realValue (TreeR.ofQ (p3bfInvSq (b+i))) = (1 : ℝ) / ((count i : ℝ) + (count b+3 : ℕ)) ^ 2 := by
  let d := TreeN.succ (TreeN.succ (TreeN.succ (b+i)))
  change realValue (TreeR.ofQ (TField.inv (TField.natCast (K := QStar) d) *
      TField.inv (TField.natCast (K := QStar) d))) = _
  rw [real_ofQ,rational_mul,evaluate_inv _ (TField.natCast_succ_ne_zero (TreeN.succ (TreeN.succ (b+i)))),
    evaluate_natCast]
  change ((count (b+i) + 1 + 1 + 1 : ℕ) : ℝ)⁻¹ * ((count (b+i) + 1 + 1 + 1 : ℕ) : ℝ)⁻¹ = _
  rw [count_add]
  push_cast
  have he : (count b : ℝ) + (count i : ℝ) + 1 + 1 + 1 = (count i : ℝ) + ((count b : ℝ) + 3) := by ring
  rw [he,one_div,← inv_pow,sq]

theorem real_half_recip (b : TreeN) :
    realValue (TreeR.ofQ (p3bfHalfRecip b)) = 1 / (2 * ((count b : ℝ) + 2)) := by
  change realValue (TreeR.ofQ (TOField.eps (K := QStar) TreeN.one *
    TField.inv (TField.natCast (K := QStar) (TreeN.succ (TreeN.succ b))))) = _
  rw [real_ofQ,rational_mul,evaluate_half,evaluate_inv _ (TField.natCast_succ_ne_zero (TreeN.succ b)),
    evaluate_natCast]
  change 1 / 2 * (((count b + 1 + 1 : ℕ) : ℝ))⁻¹ = _
  push_cast
  have he : (count b : ℝ) + 1 + 1 = (count b : ℝ) + 2 := by ring
  rw [he]
  simp only [one_div,mul_inv]

theorem real_hurwitz_partial (b : TreeN) (n : ℕ) :
    realValue (p3cnHurwitzSquarePartial b (path n)) =
      ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + (count b+3 : ℕ)) ^ 2 := by
  induction n with
  | zero =>
    rw [p3cn_hurwitz_partial_identification]
    change realValue (CSR.zero : TreeRStar) = _
    rw [real_zero,Finset.range_zero,Finset.sum_empty]
  | succ n ih =>
    rw [p3cn_hurwitz_partial_identification] at ih ⊢
    change realValue (TreeR.ofQ (p3bfInvSq (b+path n)) + p3bfInvSquarePartial b (path n)) = _
    rw [real_add,real_inverse_square_term,count_path,ih,Finset.sum_range_succ,add_comm]

variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
  (c : Child (r248Arity b))

theorem native_hurwitz_value :
    realValue (p3bfKappa o b x ρ c) = hurwitzSquare (count b+3) - 1/(2*((count b : ℝ)+2)) := by
  have h := (evaluated_native_limit_iff _ _).mp (p3cn_hurwitz_square_limit o b x ρ c)
  have he : (fun n : ℕ => realValue (p3cnHurwitzSquarePartial b (path n))) =
      fun n => ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + (count b+3 : ℕ))^2 :=
    funext (real_hurwitz_partial b)
  rw [he,real_add,real_half_recip] at h
  exact eq_sub_iff_add_eq.mpr (tendsto_nhds_unique h (hurwitz_square_hasSum _).tendsto_sum_nat)

include o x ρ c in
theorem native_hurwitz_enclosure (n : ℕ) :
    let a := count b+3
    let d := (count b : ℝ) + n + 2
    let s := ∑ i ∈ Finset.range n, (1 : ℝ) / ((i : ℝ) + (a : ℝ)) ^ 2
    s + 1/(2*d) ≤ hurwitzSquare a ∧ hurwitzSquare a ≤ s + 1/d := by
  dsimp only
  have h := p3co_hurwitz_enclosure o b x ρ c (path n)
  have h₁ := (real_le _ _).mp h.1
  have h₂ := (real_le _ _).mp h.2
  rw [real_add,real_add,real_hurwitz_partial,real_half_recip,real_half_recip,count_add,count_path,
    native_hurwitz_value o b x ρ c] at h₁
  rw [real_add,real_add,real_add,real_hurwitz_partial,real_half_recip,real_half_recip,
    count_add,count_path,native_hurwitz_value o b x ρ c] at h₂
  push_cast at h₁ h₂ ⊢
  rw [sub_add_cancel] at h₁ h₂
  constructor
  · exact h₁
  · have hdouble : (1 : ℝ) / (2*((count b : ℝ)+n+2)) + 1 / (2*((count b : ℝ)+n+2)) =
        1 / ((count b : ℝ)+n+2) := by
      have hn : (count b : ℝ) + n + 2 ≠ 0 := by positivity
      field_simp [hn]
      ring
    rw [add_assoc,hdouble] at h₂
    exact h₂

theorem hurwitz_square_finite_shift (a : ℕ) :
    hurwitzSquare a = Real.pi ^ 2 / 6 - ∑ n ∈ Finset.range a, (1 : ℝ)/(n : ℝ)^2 := by
  have h := hasSum_zeta_two.summable.sum_add_tsum_nat_add a
  have hshift : (∑' n : ℕ, (1 : ℝ) / ((n+a : ℕ) : ℝ)^2) = hurwitzSquare a := by
    unfold hurwitzSquare
    congr 1
    funext n
    rw [Nat.cast_add]
  rw [hasSum_zeta_two.tsum_eq,hshift] at h
  linarith

theorem hurwitz_square_at_three :
    hurwitzSquare 3 = Real.pi ^ 2 / 6 - 5/4 := by
  rw [hurwitz_square_finite_shift]
  norm_num [Finset.sum_range_succ,Finset.range_zero]

theorem native_basel (o : OmegaNode TreeN.zero) (x : Child (r248Arity TreeN.zero))
    (ρ : R248Word TreeN.zero) (c : Child (r248Arity TreeN.zero)) :
    realValue (p3bfKappa o TreeN.zero x ρ c) = Real.pi ^ 2 / 6 - 3/2 := by
  rw [native_hurwitz_value]
  rw [show count TreeN.zero = 0 by rfl,Nat.zero_add,Nat.cast_zero,hurwitz_square_at_three]
  ring

end

end CNNAComparison.ShellZeta
