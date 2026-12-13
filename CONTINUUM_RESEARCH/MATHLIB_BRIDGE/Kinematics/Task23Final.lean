import Kinematics.CompatibilityImports
import Kinematics.Task23ShellCompleteness

/-!
# Task 23, §§13–16 : falsification checks, statuses, packaged endpoint and axiom audit

## Falsification checks

* **F1** — equality of topologies (Task 22) is *not* used as a completeness argument.
  Completeness is not a topological invariant; the Task-22 homeomorphism is used only in
  §9, to transport an *ambient* convergent subsequence to a `δ`-convergent one, after the
  limit point has been proved to lie on the shell.
* **F2** — the Task-20 global geodesics are not used anywhere in the proof; no
  "global geodesics ⇒ completeness" step occurs (Hopf–Rinow is outside Task 23).
* **F3** — the Task-21 minimizing property is not used either; the Cauchy criterion is
  resolved directly.
* **F4** — ambient completeness is not transferred automatically: `δ` is not the ambient
  metric, and the shell membership of the ambient limit is proved explicitly
  (`Task23.mem_shell_of_tendsto`).
* **F5** — no standard hyperbolic-space, hyperboloid-model or Hadamard-manifold
  completeness theorem is imported; every ingredient is the intrinsic `B`/shell data plus
  generic metric and finite-dimensional infrastructure.

## Statuses

`geodesic completeness`, `Hopf–Rinow` and `sectional curvature` remain
`NOT_YET_FORMALIZED` (they are *not* `NEW_INPUT_REQUIRED`: no new model primitive would be
needed, only further work).  Properness of `(𝓗,δ)` is not a Task-23 target; only the
internal quantitative inclusion `Task23.shellSep_ball_subset_ambient_ball` is recorded.
-/

noncomputable section

namespace Task23

open Task9 Task10 Task11 Task21 Task22 Filter Topology

/-! ## §13 : the Task-23 status vocabulary -/

/-- The Task-23 status vocabulary. -/
inductive Task23Status
  | provedIntrinsic
  | notYetFormalized
  deriving DecidableEq, Repr

/-- `SHELL_METRIC_COMPLETE : PROVED_INTRINSIC`. -/
def metricCompletenessStatus : Task23Status := Task23Status.provedIntrinsic

/-- Geodesic completeness is not formalized (and is not a Task-23 target). -/
def geodesicCompletenessStatus : Task23Status := Task23Status.notYetFormalized

/-- Hopf–Rinow is not formalized (and is not a Task-23 target). -/
def hopfRinowStatus : Task23Status := Task23Status.notYetFormalized

/-- Sectional curvature is not formalized (and is not a Task-23 target). -/
def sectionalCurvatureStatus : Task23Status := Task23Status.notYetFormalized

/-- Properness of `(𝓗,δ)` is not claimed; only the internal ball inclusion is used. -/
def propernessStatus : Task23Status := Task23Status.notYetFormalized

theorem metricCompletenessStatus_proved :
    metricCompletenessStatus = Task23Status.provedIntrinsic := by decide

theorem geodesicCompletenessStatus_ne_proved :
    geodesicCompletenessStatus ≠ Task23Status.provedIntrinsic := by decide

theorem hopfRinowStatus_ne_proved :
    hopfRinowStatus ≠ Task23Status.provedIntrinsic := by decide

theorem sectionalCurvatureStatus_ne_proved :
    sectionalCurvatureStatus ≠ Task23Status.provedIntrinsic := by decide

theorem propernessStatus_ne_proved :
    propernessStatus ≠ Task23Status.provedIntrinsic := by decide

/-! ## §14 : the packaged endpoint -/

/-- **Task 23 (final theorem) — `SHELL_METRIC_COMPLETE`.**

For the unit future shell `𝓗 ⊆ 𝒮 = ℝ ⊕ ℝ³` with the Task-21 intrinsic metric
`δ(x,y) = arcosh B(x,y)`:

* every `δ`-Cauchy sequence is `δ`-bounded away from the distinguished point `e = 1_𝒮`;
* a bound `δ(e,x) ≤ R` forces `1 ≤ t ≤ cosh R` and `⟪u,u⟫ ≤ sinh² R`, hence an ambient
  norm bound `‖x‖ ≤ 2 cosh R` for the *actual* Lean product norm of the carrier;
* every `δ`-Cauchy sequence converges to a point of `𝓗` for `δ`;
* the metric space is complete. -/
theorem task23_shell_metric_completeness :
    (∀ u : ℕ → ShellMet, CauchySeq u →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ n, shellSep sOne (u n).pt ≤ R) ∧
    (∀ (x : Spin), x ∈ Shell → ∀ (R : ℝ), shellSep sOne x ≤ R →
      (1 ≤ x.1 ∧ x.1 ≤ Real.cosh R) ∧ sip x.2 x.2 ≤ Real.sinh R ^ 2 ∧
        ‖x‖ ≤ 2 * Real.cosh R) ∧
    (∀ (f : ℕ → Spin), (∀ k, f k ∈ Shell) → ∀ y : Spin,
      Tendsto f atTop (𝓝 y) → y ∈ Shell) ∧
    (∀ u : ℕ → ShellMet, CauchySeq u → ∃ p : ShellMet, Tendsto u atTop (𝓝 p)) ∧
    CompleteSpace ShellMet :=
  ⟨fun _ hu => cauchySeq_shellSep_sOne_bdd hu,
    fun _ hx _ hR => ⟨fst_le_cosh_of_shellSep_le hx hR, sip_le_sinh_sq_of_shellSep_le hx hR,
      norm_le_of_shellSep_le hx hR⟩,
    fun _ hf _ hy => mem_shell_of_tendsto hf hy,
    fun u hu => shell_cauchySeq_converges u hu,
    shellSpace_completeSpace⟩

/-! ## §15 : the axiom audit -/

#print axioms fst_le_cosh_of_shellSep_le
#print axioms sip_le_sinh_sq_of_shellSep_le
#print axioms norm_le_of_shellSep_le
#print axioms cauchySeq_shellSep_sOne_bdd
#print axioms continuous_NS
#print axioms exists_ambient_subseq_of_bdd
#print axioms mem_shell_of_tendsto
#print axioms tendsto_shellMet_of_tendsto_ambient
#print axioms shell_cauchySeq_converges
#print axioms shell_cauchySeq_shellSep_tendsto_zero
#print axioms shellSpace_completeSpace
#print axioms shell_metric_complete
#print axioms shellSep_ball_subset_ambient_ball
#print axioms task23_shell_metric_completeness

end Task23
