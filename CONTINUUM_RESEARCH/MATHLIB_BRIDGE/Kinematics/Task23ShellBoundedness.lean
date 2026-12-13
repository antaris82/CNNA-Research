import Kinematics.CompatibilityImports
import Kinematics.Task22Final

/-!
# Task 23, §§4–6 : from a `δ`-bound to an ambient norm bound

This module contains the *quantitative* half of the completeness proof.  Nothing new is
introduced: the carrier `𝒮 = Task9.Spin`, the shell `𝓗 = Task10.Shell`, the pairing `B`,
the intrinsic separation `δ = Task21.shellSep` and its `MetricSpace` packaging
`Task21.ShellSpace`, and the Task-22 basepoint identities and Euclidean comparison
quantity `Task22.euclidSq` are all reused verbatim.

* §4 — a `δ`-Cauchy sequence is `δ`-bounded away from the distinguished shell point
  `e = 1_𝒮` (`Task23.cauchySeq_shellSep_sOne_bdd`).
* §5 — a `δ`-bound `δ(e,x) ≤ R` forces `1 ≤ t ≤ cosh R` for the time coordinate
  (`Task23.fst_le_cosh_of_shellSep_le`), hence `⟪u,u⟫ = t² - 1 ≤ sinh² R` for the spatial
  part (`Task23.sip_le_sinh_sq_of_shellSep_le`).
* §6 — via the Task-22 comparison `‖z‖² ≤ E(z)` and `E(x) = 2t² - 1` on the shell, the
  ambient (product/sup) norm is bounded: `‖x‖ ≤ 2 cosh R`
  (`Task23.norm_le_of_shellSep_le`).  The ambient norm instance is *not* replaced.
-/

noncomputable section

namespace Task23

open Task9 Task10 Task11 Task21 Task22

/-! ## §5 : the `δ`-bound controls the time coordinate -/

/-- **§5.**  If `δ(e,x) ≤ R` for a shell point `x = (t,u)`, then `1 ≤ t ≤ cosh R`. -/
theorem fst_le_cosh_of_shellSep_le {x : Spin} (hx : x ∈ Shell) {R : ℝ}
    (hR : shellSep sOne x ≤ R) : 1 ≤ x.1 ∧ x.1 ≤ Real.cosh R := by
  refine ⟨shell_fst_ge_one hx, ?_⟩
  have hnn : 0 ≤ shellSep sOne x := shellSep_nonneg one_mem_shell hx
  have habs : |shellSep sOne x| ≤ |R| := by
    rw [abs_of_nonneg hnn, abs_of_nonneg (le_trans hnn hR)]
    exact hR
  have := Real.cosh_le_cosh.2 habs
  rw [← fst_eq_cosh_shellSep_sOne hx] at this
  exact this

/-- **§5.**  The shell equation turns the time bound into a bound for the spatial part:
`⟪u,u⟫ = t² - 1 ≤ cosh² R - 1 = sinh² R`. -/
theorem sip_le_sinh_sq_of_shellSep_le {x : Spin} (hx : x ∈ Shell) {R : ℝ}
    (hR : shellSep sOne x ≤ R) : sip x.2 x.2 ≤ Real.sinh R ^ 2 := by
  obtain ⟨h1, h2⟩ := fst_le_cosh_of_shellSep_le hx hR
  have hsip : sip x.2 x.2 = x.1 ^ 2 - 1 := sip_self_eq hx
  have hcs : Real.cosh R ^ 2 - Real.sinh R ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq R
  nlinarith [h1, h2]

/-! ## §6 : the ambient norm bound -/

/-- On the shell the Task-22 Euclidean comparison quantity is `E(x) = 2t² - 1`. -/
theorem euclidSq_shell {x : Spin} (hx : x ∈ Shell) : euclidSq x = 2 * x.1 ^ 2 - 1 := by
  rw [euclidSq, sip_self_eq hx]; ring

/-- **§6.**  A `δ`-bound from the basepoint gives an ambient norm bound, stated for the
*actual* Lean norm of the carrier (the product norm), via the Task-22 comparison
`‖z‖² ≤ E(z)`. -/
theorem norm_le_of_shellSep_le {x : Spin} (hx : x ∈ Shell) {R : ℝ}
    (hR : shellSep sOne x ≤ R) : ‖x‖ ≤ 2 * Real.cosh R := by
  obtain ⟨h1, h2⟩ := fst_le_cosh_of_shellSep_le hx hR
  have hE : ‖x‖ ^ 2 ≤ 2 * x.1 ^ 2 - 1 := by
    rw [← euclidSq_shell hx]; exact norm_sq_le_euclidSq x
  have hc : (1 : ℝ) ≤ Real.cosh R := Real.one_le_cosh R
  nlinarith [norm_nonneg x, hE, h1, h2, hc]

/-! ## §4 : a `δ`-Cauchy sequence is `δ`-bounded -/

/-- The distinguished shell point `e = 1_𝒮`, as a point of the `δ`-metric carrier. -/
def basePt : ShellMet := ⟨sOne, one_mem_shell⟩

@[simp] theorem basePt_pt : basePt.pt = sOne := rfl

/-- **§4.**  Every `δ`-Cauchy sequence in the shell is uniformly `δ`-bounded away from the
basepoint.  (The bound is global, which is stronger than the "eventual" form required.) -/
theorem cauchySeq_shellSep_sOne_bdd {u : ℕ → ShellMet} (hu : CauchySeq u) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n, shellSep sOne (u n).pt ≤ R := by
  obtain ⟨C, hC0, hC⟩ := cauchySeq_bdd hu
  refine ⟨dist basePt (u 0) + C, ?_, fun n => ?_⟩
  · have := dist_nonneg (x := basePt) (y := u 0)
    linarith
  · have htri : dist basePt (u n) ≤ dist basePt (u 0) + dist (u 0) (u n) :=
      dist_triangle _ _ _
    have hlt : dist (u 0) (u n) < C := hC 0 n
    have : dist basePt (u n) = shellSep sOne (u n).pt := rfl
    rw [this] at htri
    linarith

end Task23
