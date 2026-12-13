import Kinematics.CompatibilityImports
import Kinematics.Task22ShellTopologyBridge

/-!
# Task 22, §§14–19 : compatibility with the Task-11 smooth structure, the C¹ path metric,
the rapidity line, and the final ledger

## §14 — compatibility with the Task-11 smooth structure

The smooth structure of the shell is the Task-11 one (`Task11.shellChartedSpace`,
`Task11.shell_isManifold`) and it lives on `ShellAmb = ↥Task10.Shell`.  Task 22 changes
nothing about it: the only new statement is that the *underlying topology* of that manifold
is the `δ`-metric topology, transported by the identity map (`Task22.shellMetricChart`
exhibits the Task-11 global chart as a homeomorphism from the `δ`-metric carrier as well).

It is **not** claimed that `δ` is smooth on the diagonal; `arcosh (B(x,y))` has the usual
non-differentiability at zero distance, and no atlas is derived from `δ`.

## §15 — the C¹ path metric

Task 21 proved `shellPathDist = δ` on the shell, so §§9–13 apply verbatim to the C¹ path
distance derived from `g = -B`:  `Task22.shellPathDist_nhds_basis`.  Nothing is claimed for
piecewise-C¹ path length.

## §16 — the rapidity line

`δ(r(η₁),r(η₂)) = |η₁-η₂|` (Task 21) makes `η ↦ r(η)` an isometric embedding of `ℝ`, hence
a topological embedding into either presentation of the shell.

## §17 — falsification checks

* **F1** `ambient_dist ≠ δ`: refuted as an identity by the explicit pair
  `Task22.ambient_dist_ne_shellSep`.
* **F2** no global bi-Lipschitz comparison is claimed (`bilipschitzStatus`).
* **F3** completeness is not claimed and does not follow (`completenessStatus`).
* **F4** no curvature statement is made (`curvatureStatus`).
* **F5** no identification with standard `H³` is used: the whole proof runs through `B`,
  the shell equation and the spin-factor coordinates.
-/

noncomputable section

namespace Task22

open Task9 Task10 Task11 Task21 Filter Topology

/-! ## §14 : the Task-11 chart, seen from the `δ`-metric carrier -/

/-- **§14.**  The Task-11 global chart of the shell is also a homeomorphism from the
`δ`-metric carrier.  The manifold structure itself is untouched: it is the Task-11 one on
`ShellAmb`. -/
def shellMetricChart : ShellMet ≃ₜ (Fin 3 → ℝ) :=
  shellMetricHomeomorph.trans shellHomeomorph

@[simp] theorem shellMetricChart_apply (p : ShellMet) : shellMetricChart p = p.pt.2 := rfl

/-- **§14.**  The Task-11 smooth structure is unchanged and still lives on the ambient
presentation; Task 22 only identifies its underlying topology. -/
theorem shell_isManifold_unchanged :
    IsManifold (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ⊤ ShellAmb :=
  Task11.shell_isManifold

/-! ## §15 : the Task-21 C¹ path distance induces the same topology -/

theorem shellPathDist_set_eq (x : ShellAmb) (r : ℝ) :
    {y : ShellAmb | shellPathDist (x : Spin) (y : Spin) < r} = deltaBall x r := by
  ext y
  simp only [Set.mem_ofPred_eq, deltaBall]
  rw [shellPathDist_eq_shellSep x.2 y.2]

/-- **§15.**  The C¹ path distance derived from `g = -B` induces the pre-existing shell
topology: its balls are a neighbourhood basis. -/
theorem shellPathDist_nhds_basis (x : ShellAmb) :
    (𝓝 x).HasBasis (fun r : ℝ => 0 < r)
      (fun r => {y : ShellAmb | shellPathDist (x : Spin) (y : Spin) < r}) := by
  have h := deltaBall_nhds_basis x
  refine h.to_hasBasis (fun r hr => ⟨r, hr, ?_⟩) (fun r hr => ⟨r, hr, ?_⟩)
  · rw [shellPathDist_set_eq]
  · rw [shellPathDist_set_eq]

/-! ## §16 : the rapidity line -/

/-- The rapidity curve viewed in the `δ`-metric carrier. -/
def rapidityMet (eta : ℝ) : ShellMet := ⟨rapidityPoint eta, rapidityPoint_mem_shell eta⟩

/-- **§16.**  `η ↦ r(η)` is an isometry of `ℝ` into the `δ`-metric shell. -/
theorem rapidityMet_isometry : Isometry rapidityMet := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [dist_shellMet]
  show shellSep (rapidityPoint a) (rapidityPoint b) = dist a b
  rw [rapidity_shellSep, Real.dist_eq]

/-- **§16.**  Consequently the rapidity parametrisation is a topological embedding into the
*ambient* shell as well: the topology induced on the rapidity geodesic is the ordinary
topology of the real rapidity parameter. -/
theorem rapidity_isEmbedding :
    IsEmbedding (fun eta : ℝ => toAmbientShell (rapidityMet eta)) :=
  shellMetricHomeomorph.isEmbedding.comp rapidityMet_isometry.isEmbedding

/-! ## §17–19 : statuses -/

/-- The Task-22 status vocabulary. -/
inductive Task22Status
  | provedIntrinsic
  | notYetFormalized
  deriving DecidableEq, Repr

/-- **F2.**  No global bi-Lipschitz comparison between the ambient distance and `δ` is
claimed or used. -/
def bilipschitzStatus : Task22Status := Task22Status.notYetFormalized

/-- **F3.**  Completeness does not follow from equality of topologies and is not claimed. -/
def completenessStatus : Task22Status := Task22Status.notYetFormalized

/-- **F4.**  No curvature statement follows from this identification. -/
def curvatureStatus : Task22Status := Task22Status.notYetFormalized

/-- The topology identification itself is proved. -/
def topologyIdentificationStatus : Task22Status := Task22Status.provedIntrinsic

theorem bilipschitzStatus_ne_proved :
    bilipschitzStatus ≠ Task22Status.provedIntrinsic := by decide

theorem completenessStatus_ne_proved :
    completenessStatus ≠ Task22Status.provedIntrinsic := by decide

theorem curvatureStatus_ne_proved :
    curvatureStatus ≠ Task22Status.provedIntrinsic := by decide

/-! ## The packaged endpoint -/

/-- **Task 22 (final theorem) — `SHELL_METRIC_TOPOLOGY_IDENTIFIED`.**

For the unit future shell `𝓗`:

* the identity point map is continuous from the ambient (Task-11) presentation to the
  `δ`-metric (Task-21) presentation, and back;
* hence it is a homeomorphism, and the pre-existing shell topology is exactly the topology
  induced by `δ`;
* the `δ`-balls form a neighbourhood basis of the pre-existing shell topology;
* `δ` is invariant under every intrinsic Lorentz transformation, and each fixed `L ∈ G_L`
  is a homeomorphism of the ambient shell;
* the basepoint formula `B(e,y) = y₀`, `δ(e,y) = arcosh y₀` holds. -/
theorem task22_shell_topology_bridge :
    Continuous (toMetricShell : ShellAmb → ShellMet) ∧
    Continuous (toAmbientShell : ShellMet → ShellAmb) ∧
    (∀ p : ShellMet, ((shellMetricHomeomorph p : ShellAmb) : Spin) = p.pt) ∧
    (∀ x : ShellAmb, (shellMetricHomeomorph.symm x).pt = (x : Spin)) ∧
    ((inferInstance : TopologicalSpace ShellAmb)
      = TopologicalSpace.induced (toMetricShell : ShellAmb → ShellMet) inferInstance) ∧
    (∀ x : ShellAmb, (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (deltaBall x)) ∧
    (∀ (F : Spin ≃ₗ[ℝ] Spin), F ∈ GLor → ∀ x y : Spin,
      shellSep (F x) (F y) = shellSep x y) ∧
    (∀ y : Spin, BS sOne y = y.1 ∧ shellSep sOne y = Real.arcosh y.1) :=
  ⟨continuous_toMetricShell, continuous_toAmbientShell, fun _ => rfl, fun _ => rfl,
    shellAmb_topology_eq_induced, deltaBall_nhds_basis,
    fun _ hF x y => shellSep_GLor hF x y,
    fun y => ⟨BS_sOne_left y, shellSep_sOne y⟩⟩

#print axioms shellSep_GLor
#print axioms metricIsometry
#print axioms ambientHomeomorph
#print axioms BS_sOne_left
#print axioms shellSep_sOne
#print axioms euclidSq_sub_sOne
#print axioms norm_sub_sOne_two_sided
#print axioms ambient_dist_ne_shellSep
#print axioms continuous_toMetricShell
#print axioms continuous_toAmbientShell
#print axioms shellSep_transport
#print axioms shellMetricHomeomorph
#print axioms shellAmb_topology_eq_induced
#print axioms shellMet_topology_eq_induced
#print axioms deltaBall_nhds_basis
#print axioms shellPathDist_nhds_basis
#print axioms rapidityMet_isometry
#print axioms rapidity_isEmbedding
#print axioms task22_shell_topology_bridge

end Task22
