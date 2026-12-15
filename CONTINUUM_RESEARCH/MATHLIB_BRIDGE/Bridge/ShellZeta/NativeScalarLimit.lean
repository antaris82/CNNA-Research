import Bridge.RealEvaluation
-- CL-87 (claim 204402775e494565ad753adf46d0447f): accepted candidate NativeScalarLimit.lean, body verbatim; integrated as comparison module Bridge.ShellZeta.NativeScalarLimit.
-- No import line was renamed; all other lines are unchanged.

namespace CNNAComparison.ShellZeta

open Filter Topology

noncomputable section

theorem evaluated_native_limit_iff (f : TreeN → TreeRStar) (z : TreeRStar) :
    TreeR.ConvergesTo f z ↔ Tendsto (fun n : ℕ => realValue (f (path n))) atTop (𝓝 (realValue z)) := by
  constructor
  · intro h
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := precision_cofinal ε hε
    obtain ⟨N,hN⟩ := h k
    refine ⟨count N,?_⟩
    intro n hn
    have hh := hN (path n) ((count_le _ _).mpr (by rwa [count_path]))
    have h₁ := (real_le _ _).mp hh.1
    have h₂ := (real_le _ _).mp hh.2
    rw [real_add,real_ofQ] at h₁ h₂
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · intro h k
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h _ (positive_precision k)
    refine ⟨path N,?_⟩
    intro n hn
    have hs := (count_le _ _).mp hn
    rw [count_path] at hs
    have hd := hN (count n) hs
    rw [path_count,Real.dist_eq,abs_lt] at hd
    constructor
    · apply (real_le _ _).mpr
      rw [real_add,real_ofQ]
      linarith [hd.2]
    · apply (real_le _ _).mpr
      rw [real_add,real_ofQ]
      linarith [hd.1]

theorem evaluate_natCast (n : TreeN) :
    rationalValue (TField.natCast (K := QStar) n) = (count n : ℝ) := by
  induction n with
  | nil => change rationalValue (CSR.zero : QStar) = ((0 : ℕ) : ℝ); rw [rational_zero,Nat.cast_zero]
  | cons c n ih =>
    cases c
    change rationalValue ((CSR.one : QStar) + TField.natCast n) = ((count n+1 : ℕ) : ℝ)
    rw [rational_add,rational_one,ih,Nat.cast_add,Nat.cast_one,add_comm]

theorem evaluate_inv (q : QStar) (hq : q ≠ CSR.zero) :
    rationalValue (TField.inv q) = (rationalValue q)⁻¹ := by
  have hn : rationalValue q ≠ 0 := fun h => hq (rational_injective (h.trans rational_zero.symm))
  have he := congrArg rationalValue (TField.mul_inv_cancel' hq)
  rw [rational_mul,rational_one] at he
  rw [← one_div]
  exact (eq_div_iff hn).2 ((mul_comm _ _).trans he)

theorem evaluate_half :
    rationalValue (TOField.eps (K := QStar) TreeN.one) = 1/2 := by
  have h := (TOField.eps_succ_add (K := QStar) TreeN.zero).trans TOField.eps_zero
  have he := congrArg rationalValue h
  rw [rational_add,rational_one] at he
  change rationalValue (TOField.eps (K := QStar) TreeN.one) + rationalValue (TOField.eps (K := QStar) TreeN.one) = 1 at he
  linarith

end

end CNNAComparison.ShellZeta
