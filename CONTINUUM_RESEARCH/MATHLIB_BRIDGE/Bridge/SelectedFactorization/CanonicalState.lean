import Phase3_0212.CL30NativeFactorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
-- CL-30 (claim 45b0e1ad967b41149c649f31aef3f1dc): accepted candidate CanonicalState.lean, body verbatim; integrated as comparison module Bridge.SelectedFactorization.CanonicalState.
-- Only import lines were renamed: candidate-local imports to the integrated module paths; all other lines are unchanged.

open LocalStar LocalStar.Rootless ListOps

namespace CNNAComparison.CL30

private theorem length_mapL {A B : Type} (f : A → B) (l : List A) :
        (mapL f l).length = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [mapL, List.length_cons, ih]

private theorem length_appL {A : Type} (l m : List A) :
        (appL l m).length = l.length + m.length := by
    induction l with
    | nil => simp only [appL, List.length_nil, Nat.zero_add]
    | cons a l ih => simp only [appL, List.length_cons, ih, Nat.add_right_comm l.length]

private theorem enum_length (b : TreeN) : (Child.enum b).length = b.length := by
    induction b with
    | nil => rfl
    | cons a b ih =>
      rw [Child.enum, length_appL, length_mapL, ih]
      rfl

theorem selected_count (b : TreeN) : (omegaSelectedChildIndices b).length = b.length + 1 := by
    rw [omegaSelectedChildIndices, length_mapL, enum_length]
    rfl

theorem selected_count_strict {b d : TreeN} (h : TreeN.PathLT b d) :
        (omegaSelectedChildIndices b).length < (omegaSelectedChildIndices d).length := by
    have hl : b.length < d.length := by
        induction h with
        | zero_lt a l => exact Nat.zero_lt_succ _
        | succ_lt a b h ih => exact Nat.succ_lt_succ ih
    rw [selected_count, selected_count]
    exact Nat.succ_lt_succ hl

variable (p : OmegaNode TreeN.zero)

local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "L" => omegaSelectedChildIndices
local notation "S" => cl22Child p
local notation "T" => cl22Back p

def childRange (c : TreeN) : H → H := fun x => S c (T c x)

noncomputable def canonicalDepthOne (φ : (H → H) → ℝ) (b : TreeN) :=
    ∀ c, InL c (L b) → φ (childRange p c) = 1 / ((L b).length : ℝ)

theorem no_joint_canonical_marginals (φ : (H → H) → ℝ) (b d : TreeN)
        (hbd : TreeN.PathLT b d)
        (hb : canonicalDepthOne p φ b) (hd : canonicalDepthOne p φ d) : False := by
    have hh := (hb _ (LocalStar.Rootless.CL30.selected_zero_mem b)).symm.trans
        (hd _ (LocalStar.Rootless.CL30.selected_zero_mem d))
    have hb' : (0 : ℝ) < ((L b).length : ℝ) := by
        rw [selected_count, Nat.cast_add, Nat.cast_one]
        exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have hd' : ((L b).length : ℝ) < ((L d).length : ℝ) := by
        exact_mod_cast selected_count_strict hbd
    have hlt : 1 / ((L d).length : ℝ) < 1 / ((L b).length : ℝ) :=
        one_div_lt_one_div_of_lt hb' hd'
    exact (ne_of_lt hlt) hh.symm

theorem distinct_arity_marginal_error (φ : (H → H) → ℝ) (b d : TreeN)
        (hbd : TreeN.PathLT b d) (ε : ℝ)
        (hb : ∀ c, InL c (L b) → |φ (childRange p c) - 1 / ((L b).length : ℝ)| ≤ ε)
        (hd : ∀ c, InL c (L d) → |φ (childRange p c) - 1 / ((L d).length : ℝ)| ≤ ε) :
        (1 / ((L b).length : ℝ) - 1 / ((L d).length : ℝ)) / 2 ≤ ε := by
    have hb' := (abs_le.mp (hb _ (LocalStar.Rootless.CL30.selected_zero_mem b))).1
    have hd' := (abs_le.mp (hd _ (LocalStar.Rootless.CL30.selected_zero_mem d))).2
    have hcard : ((L b).length : ℝ) < ((L d).length : ℝ) := by
        exact_mod_cast selected_count_strict hbd
    have hpos : (0 : ℝ) < ((L b).length : ℝ) := by
        rw [selected_count, Nat.cast_add, Nat.cast_one]
        exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have he : 0 < 1 / ((L b).length : ℝ) - 1 / ((L d).length : ℝ) :=
        sub_pos.mpr (one_div_lt_one_div_of_lt hpos hcard)
    linarith

theorem binary_ternary_marginal_error (φ : (H → H) → ℝ) (ε : ℝ)
        (hb : |φ (childRange p TreeN.zero) - 1/2| ≤ ε)
        (hd : |φ (childRange p TreeN.zero) - 1/3| ≤ ε) : (1:ℝ)/12 ≤ ε := by
    have hl := (abs_le.mp hb).1
    have hr := (abs_le.mp hd).2
    linarith

theorem no_joint_canonical_GNS_seed (φ : (H → H) → ℝ) (b d : TreeN)
        (hbd : TreeN.PathLT b d)
        (hb : ∀ c, InL c (L b) → φ (childRange p c) =
          Real.exp (-Real.log ((L b).length : ℝ)))
        (hd : ∀ c, InL c (L d) → φ (childRange p c) =
          Real.exp (-Real.log ((L d).length : ℝ))) : False := by
    apply no_joint_canonical_marginals p φ b d hbd
    · intro c hc
      have hpos : (0 : ℝ) < ((L b).length : ℝ) := by
          rw [selected_count, Nat.cast_add, Nat.cast_one]
          exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
      rw [hb c hc, Real.exp_neg, Real.exp_log hpos, one_div]
    · intro c hc
      have hpos : (0 : ℝ) < ((L d).length : ℝ) := by
          rw [selected_count, Nat.cast_add, Nat.cast_one]
          exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
      rw [hd c hc, Real.exp_neg, Real.exp_log hpos, one_div]

theorem binary_ternary_selected_counts :
        (L (TreeN.succ TreeN.zero)).length = 2 ∧
        (L (TreeN.succ (TreeN.succ TreeN.zero))).length = 3 :=
    ⟨rfl, rfl⟩

theorem binary_ternary_scalar_midpoint :
        |(5:ℝ)/12 - 1/2| = 1/12 ∧ |(5:ℝ)/12 - 1/3| = 1/12 := by
    norm_num

end CNNAComparison.CL30

#print axioms CNNAComparison.CL30.selected_count_strict
#print axioms CNNAComparison.CL30.no_joint_canonical_marginals
#print axioms CNNAComparison.CL30.distinct_arity_marginal_error
#print axioms CNNAComparison.CL30.binary_ternary_marginal_error
#print axioms CNNAComparison.CL30.no_joint_canonical_GNS_seed

#print axioms CNNAComparison.CL30.binary_ternary_selected_counts
