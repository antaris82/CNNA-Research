import Bridge.ShellZeta.OmegaHurwitzSquare
-- CL-87 (claim 204402775e494565ad753adf46d0447f): accepted candidate OmegaShellFraction.lean, body verbatim; integrated as comparison module Bridge.ShellZeta.OmegaShellFraction.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

namespace CNNAComparison.ShellZeta

open LocalStar LocalStar.Rootless
open scoped BigOperators

noncomputable section

variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
  (c : Child (r248Arity b))

def actualSingletonShell : R174Vector o :=
  r165ShellMode o (OmegaHaarAnchorIndex.root (r249Deep o b b (x::ρ))) c.idx [c.idx]

def actualShellFraction : ℝ :=
  let a := actualSingletonShell o b x ρ c
  let p := p3bdProjector o b x ρ a
  realValue (omegaHaarCompletion_pair o p p) / realValue (omegaHaarCompletion_pair o a a)

theorem real_shell_energy :
    realValue (omegaHaarCompletion_pair o (actualSingletonShell o b x ρ c)
      (actualSingletonShell o b x ρ c)) = 1/2 := by
  unfold actualSingletonShell
  rw [p3be_singleton_shell_energy,p3bf_shell_half,real_ofQ,evaluate_half]

theorem real_shell_fraction_is_kappa :
    actualShellFraction o b x ρ c = realValue (p3bfKappa o b x ρ c) := by
  let a := actualSingletonShell o b x ρ c
  let p := p3bdProjector o b x ρ a
  have he := congrArg realValue (p3bf_kappa_energy_ratio o b x ρ c)
  change realValue (p3bfKappa o b x ρ c * omegaHaarCompletion_pair o a a) =
    realValue (omegaHaarCompletion_pair o p p) at he
  rw [real_mul] at he
  change realValue (omegaHaarCompletion_pair o p p) / realValue (omegaHaarCompletion_pair o a a) = _
  apply (div_eq_iff (show realValue (omegaHaarCompletion_pair o a a) ≠ 0 by
    change realValue (omegaHaarCompletion_pair o (actualSingletonShell o b x ρ c)
      (actualSingletonShell o b x ρ c)) ≠ 0
    rw [real_shell_energy]
    norm_num)).2
  exact he.symm

theorem actual_shell_fraction_hurwitz :
    actualShellFraction o b x ρ c = hurwitzSquare (count b+3) - 1/(2*((count b : ℝ)+2)) := by
  rw [real_shell_fraction_is_kappa,native_hurwitz_value]

theorem actual_shell_fraction_finite_correction :
    actualShellFraction o b x ρ c =
      Real.pi ^ 2 / 6 - ((∑ k ∈ Finset.range (count b+3), (1 : ℝ)/(k : ℝ)^2) +
        1/(2*((count b : ℝ)+2))) := by
  rw [actual_shell_fraction_hurwitz,hurwitz_square_finite_shift,sub_sub]

theorem actual_shell_fraction_basel (o : OmegaNode TreeN.zero) (x : Child (r248Arity TreeN.zero))
    (ρ : R248Word TreeN.zero) (c : Child (r248Arity TreeN.zero)) :
    actualShellFraction o TreeN.zero x ρ c = Real.pi ^ 2 / 6 - 3/2 := by
  rw [real_shell_fraction_is_kappa,native_basel]

theorem actual_shell_fraction_interval :
    0 < actualShellFraction o b x ρ c ∧
      actualShellFraction o b x ρ c ≤ 1/(2*((count b : ℝ)+2)) := by
  constructor
  · have h := (native_hurwitz_enclosure o b x ρ c 1).1
    norm_num [Finset.sum_range_succ,Finset.range_zero] at h
    rw [actual_shell_fraction_hurwitz]
    have hb : 0 ≤ (count b : ℝ) := Nat.cast_nonneg _
    apply sub_pos.mpr
    refine lt_of_lt_of_le ?_ h
    have h2 : (count b : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (count b : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h2,h3]
    nlinarith
  · have h := (native_hurwitz_enclosure o b x ρ c 0).2
    norm_num [Finset.range_zero] at h
    rw [actual_shell_fraction_hurwitz]
    have ht : (((count b : ℝ)+2))⁻¹ = 2 * (1/(2*((count b : ℝ)+2))) := by
      have hn : (count b : ℝ)+2 ≠ 0 := by positivity
      field_simp [hn]
    rw [ht] at h
    linarith

end

end CNNAComparison.ShellZeta
