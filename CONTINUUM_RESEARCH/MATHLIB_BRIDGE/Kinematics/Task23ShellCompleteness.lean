import Kinematics.CompatibilityImports
import Kinematics.Task23ShellLimit

/-!
# Task 23, §§10–11 : every `δ`-Cauchy sequence converges, and the `CompleteSpace` packaging

The chain assembled here is exactly the one prescribed:

`δ`-Cauchy ⇒ `δ`-bounded from `e` (§4) ⇒ `1 ≤ t ≤ cosh R` (§5) ⇒ ambient norm bound (§6)
⇒ ambient convergent subsequence (§7) ⇒ the ambient limit is a shell point (§8)
⇒ `δ`-convergent subsequence, through the Task-22 bridge (§9)
⇒ the whole Cauchy sequence `δ`-converges (§10).

No standard hyperbolic-space completeness theorem is used, the topology equivalence of
Task 22 is *not* used as a substitute for completeness (which is not a topological
invariant), and neither the Task-20 global geodesics nor the Task-21 minimizing property
enter the argument.
-/

noncomputable section

namespace Task23

open Task9 Task10 Task11 Task21 Task22 Filter Topology

/-! ## §10 : the sequence theorem -/

/-- **§10 (Task-23 endpoint, sequence form).**  Every `δ`-Cauchy sequence of shell points
converges, for the intrinsic metric `δ(x,y) = arcosh B(x,y)`, to a point of the shell. -/
theorem shell_cauchySeq_converges (u : ℕ → ShellMet) (hu : CauchySeq u) :
    ∃ p : ShellMet, Tendsto u atTop (𝓝 p) := by
  -- §4 : the sequence is `δ`-bounded away from the basepoint
  obtain ⟨R, -, hR⟩ := cauchySeq_shellSep_sOne_bdd hu
  -- §§5–6 : hence uniformly bounded in the ambient norm
  have hnorm : ∀ n, ‖(u n).pt‖ ≤ 2 * Real.cosh R := fun n =>
    norm_le_of_shellSep_le (u n).pt_mem (hR n)
  -- §7 : an ambient convergent subsequence
  obtain ⟨y, φ, hφ, htend⟩ := exists_ambient_subseq_of_bdd hnorm
  -- §8 : the ambient limit is a shell point
  have hy : y ∈ Shell :=
    mem_shell_of_tendsto (f := fun k => (u (φ k)).pt) (fun k => (u (φ k)).pt_mem) htend
  refine ⟨⟨y, hy⟩, ?_⟩
  -- §9 : the subsequence converges for `δ` as well
  have hsub : Tendsto (fun k => u (φ k)) atTop (𝓝 (⟨y, hy⟩ : ShellMet)) :=
    tendsto_shellMet_of_tendsto_ambient (p := fun k => u (φ k)) (q := ⟨y, hy⟩) htend
  -- §10 : Cauchy plus a convergent subsequence gives convergence of the whole sequence
  exact tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop hsub

/-- **§10 (unpackaged form).**  Spelled out with the separation `δ` itself: for every
`δ`-Cauchy sequence of shell points there is a shell point `x_∞` with
`δ(u n, x_∞) → 0`. -/
theorem shell_cauchySeq_shellSep_tendsto_zero (u : ℕ → ShellMet) (hu : CauchySeq u) :
    ∃ x : Spin, x ∈ Shell ∧ Tendsto (fun n => shellSep (u n).pt x) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := shell_cauchySeq_converges u hu
  refine ⟨p.pt, p.pt_mem, ?_⟩
  have h := tendsto_iff_dist_tendsto_zero.1 hp
  simpa [dist_shellMet] using! h

/-! ## §11 : the `CompleteSpace` packaging -/

/-- **§11 (Task-23 endpoint).**  The Task-21 metric space of the unit future shell,
carrying `δ(x,y) = arcosh B(x,y)`, is a complete metric space. -/
instance shellSpace_completeSpace : CompleteSpace ShellMet :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => shell_cauchySeq_converges u hu

/-- **§11 (named form).**  `SHELL_METRIC_COMPLETE`. -/
theorem shell_metric_complete : CompleteSpace ShellMet := shellSpace_completeSpace

/-! ## §12 (optional, internal) : the closed `δ`-balls around the basepoint -/

/-- The `δ`-bounded set around the basepoint is contained in an ambient closed ball; this
is the quantitative content behind §7, recorded separately. -/
theorem shellSep_ball_subset_ambient_ball (R : ℝ) :
    {x : Spin | x ∈ Shell ∧ shellSep sOne x ≤ R}
      ⊆ Metric.closedBall (0 : Spin) (2 * Real.cosh R) := by
  intro x hx
  simpa [Metric.mem_closedBall, dist_eq_norm] using norm_le_of_shellSep_le hx.1 hx.2

end Task23
