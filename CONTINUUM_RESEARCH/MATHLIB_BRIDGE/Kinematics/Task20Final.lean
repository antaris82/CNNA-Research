import Kinematics.CompatibilityImports
import Kinematics.Task20PlaneUniqueness
import Kinematics.Task20Falsification

/-!
# Task 20 : final packaging — the geodesics of the unit future shell

The dependency chain requested in §2 is realised as follows.

```
(N,B,future cone)                       Task9.NS, Task9.BS, Task9.ConeS      [frozen]
      ↓
smooth shell 𝓗                         Task10.Shell, Task11.shell_isManifold [frozen]
      ↓
tangent spaces x^{⊥B}                   Task11.TangentAt                      [frozen]
      ↓
metric g = -B|T𝓗                       Task11.gMetric, tangent_pos_definite  [frozen]
      ↓
canonical projection P_x                Task20.Pr                             [§4, proved]
      ↓
induced connection ∇ = P ∘ D            Task20.covD                           [§5, proved]
      ↓  metric + torsion free          Task20.shell_induced_connection_is_levi_civita
      ↓
geodesic equation                       Task20.covDAlong                      [§10]
      ↓
explicit geodesics                      Task20.shell_explicit_geodesic        [§10, proved]
```

`Task20.task20_shell_geodesics` collects the endpoint statements.  Statuses:

* tangent projection: **DERIVED** (§4);
* induced covariant derivative: **CONSTRUCTED** (§5);
* metric compatibility: **PROVED** (§6);
* torsion freeness: **PROVED** (§6);
* Levi-Civita identification: **LEVI_CIVITA_DERIVED**, in the sense that the induced
  connection is proved to be a torsion-free metric connection for `g`; the abstract
  uniqueness clause of the fundamental lemma is not itself formalised here;
* explicit `cosh/sinh` curve on the future shell: **PROVED** (§8);
* geodesic equation for it: **PROVED** (§10);
* arbitrary initial data `(x,v)`: **COVERED** (§10);
* uniqueness: **GEODESIC_EXISTENCE_EXPLICITLY_PROVED** together with plane uniqueness
  (§§7, 11); unrestricted uniqueness is `GEODESIC_UNIQUENESS_NOT_YET_FORMALIZED`;
* Task-10 rapidity curve: **SPECIAL CASE** (§13);
* falsification F3: the overclaim is **refuted** by an explicit counterexample.
-/

noncomputable section

namespace Task20

open Task9 Task10 Task11

/-- **Task 20 (final theorem).**  The geodesics of the unit future shell `(𝓗, g = -B)`,
in the existence direction from arbitrary tangent initial data, together with the
structural facts they rest on. -/
theorem task20_shell_geodesics :
    -- §4 : the canonical tangential projection
    (∀ {x : Spin}, x ∈ Shell → ∀ z : Spin,
        BS x (Pr x z) = 0 ∧ Pr x z ∈ TangentAt x ∧ z = Pr x z + BS x z • x) ∧
    (∀ {x v : Spin}, v ∈ TangentAt x → Pr x v = v) ∧
    -- §6 : the induced connection is a torsion-free metric connection
    (∀ {Y Z : Spin → Spin} {x : Spin}, DifferentiableAt ℝ Y x → DifferentiableAt ℝ Z x →
        Y x ∈ TangentAt x → Z x ∈ TangentAt x → ∀ X : Spin,
        fderiv ℝ (fun y => gMetric (Y y) (Z y)) x X
          = gMetric (covD Y x X) (Z x) + gMetric (Y x) (covD Z x X)) ∧
    (∀ {X Y : Spin → Spin} {x : Spin}, x ∈ Shell → Differentiable ℝ X → Differentiable ℝ Y →
        IsTangentField X → IsTangentField Y → torsion X Y x = 0) ∧
    -- §§8-10 : the explicit geodesics, from arbitrary initial data
    (∀ {x v : Spin}, x ∈ Shell → v ∈ TangentAt x →
        shellGeo x v 0 = x ∧
        HasDerivAt (shellGeo x v) v 0 ∧
        (∀ t, shellGeo x v t ∈ Shell) ∧
        (∀ t, shellGeo x v t ∈ Submodule.span ℝ ({x, v} : Set Spin)) ∧
        (∀ t, covDAlong (shellGeo x v) (deriv (shellGeo x v)) t = 0)) ∧
    -- §13 : the Task-10 rapidity curve is the special case (1_𝒮, e)
    (∀ eta : ℝ, rapidityPoint eta = shellGeo sOne rapDir eta) ∧
    -- §14 F3 : preserving `N` is strictly weaker than being a geodesic
    ((∀ t : ℝ, badCurve t ∈ Shell) ∧ covDAlong badCurve (deriv badCurve) 0 ≠ 0) := by
  refine ⟨fun hx z => ⟨BS_Pr hx z, Pr_mem_tangent hx z, Pr_decomposition _ z⟩,
    fun hv => Pr_of_mem_tangent hv,
    fun hY hZ hYt hZt X => covD_metric_compat hY hZ hYt hZt X,
    fun hx hX hY hXt hYt => covD_torsion_free hx hX hY hXt hYt,
    fun hx hv => ⟨shellGeo_zero _ _, ?_, fun t => shellGeo_mem_shell hx hv t,
      fun t => shellGeo_mem_span _ _ t, fun t => shell_explicit_geodesic' hx hv t⟩,
    rapidityPoint_eq_shellGeo,
    ⟨badCurve_mem_shell, badCurve_not_geodesic⟩⟩
  have := hasDerivAt_shellGeo hx hv 0
  rwa [shellGeoVel_zero] at this

#print axioms task20_shell_geodesics
#print axioms shell_explicit_geodesic
#print axioms shell_geodesic_existence
#print axioms shell_plane_geodesic_unique
#print axioms shell_induced_connection_is_levi_civita
#print axioms badCurve_not_geodesic

end Task20
