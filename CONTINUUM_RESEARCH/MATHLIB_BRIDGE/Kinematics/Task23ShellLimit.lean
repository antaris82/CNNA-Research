import Kinematics.CompatibilityImports
import Kinematics.Task23ShellBoundedness

/-!
# Task 23, §§7–9 : the ambient subsequential limit and its return to the `δ`-metric

* §7 — an ambient-norm-bounded sequence of carrier points has a convergent subsequence.
  This uses only the finite dimensionality of `𝒮 = ℝ ⊕ ℝ³` through the compactness of a
  closed ambient ball (`Task23.exists_ambient_subseq_of_bdd`).  No `ProperSpace`
  development of the *shell* is undertaken.
* §8 — the ambient limit of shell points is again a shell point
  (`Task23.mem_shell_of_tendsto`): `N` is a polynomial, hence ambient-continuous, so
  `N(x_∞) = 1`; and the first coordinate is ambient-continuous with `t_n ≥ 1`, so
  `t_∞ ≥ 1 > 0`, which is the future-component half of `Task10.mem_shell_iff`.
* §9 — ambient convergence of shell points implies `δ`-convergence
  (`Task23.tendsto_shellMet_of_tendsto_ambient`).  This is exactly where the Task-22
  bridge (`Task22.continuous_toMetricShell`) is consumed; the topology equivalence is not
  reproved.
-/

noncomputable section

namespace Task23

open Task9 Task10 Task11 Task21 Task22 Filter Topology

/-! ## §8 (preliminary) : ambient continuity of the intrinsic quadratic form -/

/-- The intrinsic norm form `N` is ambient-continuous (it is a polynomial in the four
carrier coordinates). -/
theorem continuous_NS : Continuous (NS : Spin → ℝ) := by
  have h : (NS : Spin → ℝ)
      = fun x : Spin => x.1 ^ 2 - (x.2 0 * x.2 0 + x.2 1 * x.2 1 + x.2 2 * x.2 2) := by
    funext x; rw [NS]; rfl
  rw [h]
  fun_prop

/-! ## §7 : the ambient convergent subsequence -/

/-- **§7.**  A sequence of carrier points with a uniform ambient norm bound has a
subsequence converging in the ambient finite-dimensional topology. -/
theorem exists_ambient_subseq_of_bdd {f : ℕ → Spin} {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C) :
    ∃ (y : Spin) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k => f (φ k)) atTop (𝓝 y) := by
  have hcomp : IsCompact (Metric.closedBall (0 : Spin) C) := isCompact_closedBall _ _
  have hmem : ∀ n, f n ∈ Metric.closedBall (0 : Spin) C := by
    intro n
    simpa [Metric.mem_closedBall, dist_eq_norm] using hC n
  obtain ⟨y, -, φ, hφ, htend⟩ := hcomp.tendsto_subseq hmem
  exact ⟨y, φ, hφ, htend⟩

/-! ## §8 : the ambient limit stays on the unit future shell -/

/-- **§8.**  The unit future shell is closed for the ambient topology, in the sequential
form actually needed: an ambient limit of shell points is a shell point. -/
theorem mem_shell_of_tendsto {f : ℕ → Spin} (hf : ∀ k, f k ∈ Shell) {y : Spin}
    (hy : Tendsto f atTop (𝓝 y)) : y ∈ Shell := by
  have hN : Tendsto (fun k => NS (f k)) atTop (𝓝 (NS y)) :=
    (continuous_NS.tendsto y).comp hy
  have hN1 : NS y = 1 := by
    have hconst : (fun k => NS (f k)) = fun _ : ℕ => (1 : ℝ) := by
      funext k; exact (hf k).1
    rw [hconst] at hN
    exact tendsto_nhds_unique hN tendsto_const_nhds
  have hfst : Tendsto (fun k => (f k).1) atTop (𝓝 y.1) :=
    (continuous_fst.tendsto y).comp hy
  have ht : (1 : ℝ) ≤ y.1 :=
    ge_of_tendsto hfst (Eventually.of_forall fun k => shell_fst_ge_one (hf k))
  rw [mem_shell_iff]
  refine ⟨lt_of_lt_of_le zero_lt_one ht, ?_⟩
  have : NS y = y.1 ^ 2 - sip y.2 y.2 := rfl
  rw [this] at hN1
  exact hN1

/-! ## §9 : back to the intrinsic metric, via the Task-22 bridge -/

/-- **§9.**  Ambient convergence of a sequence of shell points to a shell point implies
`δ`-convergence of the corresponding points of the Task-21 metric carrier.  The only
input is the Task-22 continuity of the identity map `ShellAmb → ShellMet`. -/
theorem tendsto_shellMet_of_tendsto_ambient {p : ℕ → ShellMet} {q : ShellMet}
    (h : Tendsto (fun k => (p k).pt) atTop (𝓝 q.pt)) : Tendsto p atTop (𝓝 q) := by
  have hsub : Tendsto (fun k => toAmbientShell (p k)) atTop (𝓝 (toAmbientShell q)) :=
    tendsto_subtype_rng.2 h
  have hmet := (continuous_toMetricShell.tendsto (toAmbientShell q)).comp hsub
  have hid : (toMetricShell ∘ fun k => toAmbientShell (p k)) = p := by
    funext k; exact ShellSpace.eq_of_pt rfl
  have hq : toMetricShell (toAmbientShell q) = q := ShellSpace.eq_of_pt rfl
  rw [hid, hq] at hmet
  exact hmet

end Task23
