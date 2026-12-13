import Kinematics.CompatibilityImports
import Kinematics.Task21ShellMinimizing

/-!
# Task 21 : final packaging — the intrinsic path distance of the unit future shell

The chain of Task 21 is

```
explicit shell geodesics       Task20.shell_explicit_geodesic          [Task 20]
        ↓
intrinsic separation           Task21.BS_ge_one, Task21.BS_eq_one_iff  [§3, proved]
        ↓
candidate separation δ         Task21.shellSep                          [§4]
        ↓  metric axioms       Task21.shellSep_is_metric, MetricSpace ShellSpace  [§5, proved]
        ↓
canonical joining geodesic     Task21.joinGeo, Task21.joinGeo_shellSep  [§6, proved]
        ↓  unit speed, length  Task21.length_joinGeo                    [§7, proved]
        ↓  arbitrary curves    Task21.shellCurve_length_ge              [§9, proved]
        ↓
path distance                  Task21.shellPathDist_eq                  [§12, proved]
```

Statuses (§17):

* `B(x,y) ≥ 1` — **PROVED_INTRINSIC** (`Task21.BS_ge_one`);
* `B(x,y) = 1 ↔ x = y` — **PROVED_INTRINSIC** (`Task21.BS_eq_one_iff`);
* `δ(x,y) = arcosh B(x,y)` — **PROVED_INTRINSIC** (definition `Task21.shellSep`, with
  §4 properties);
* `δ` is a metric — **PROVED_INTRINSIC** (`Task21.shellSep_is_metric`, and the
  `MetricSpace` instance on `Task21.ShellSpace`);
* canonical joining geodesic — **PROVED_INTRINSIC** (`Task21.joinGeo_shellSep`);
* unit speed — **PROVED_INTRINSIC** (`Task21.gMetric_joinGeoVel`);
* length of the joining segment `= δ` — **PROVED_INTRINSIC** (`Task21.length_joinGeo`);
* arbitrary-curve lower bound — **PROVED_INTRINSIC** (`Task21.shellCurve_length_ge`);
* path distance `= δ` — **PROVED_INTRINSIC** (`Task21.shellPathDist_eq`);
* canonical geodesic is minimizing — **PROVED_CANONICAL_INSTANCE**
  (`Task21.joinGeo_minimizing`);
* uniqueness of minimizing geodesics — **NOT_YET_FORMALIZED** (§18);
* rapidity distance `= |η₁-η₂|` — **PROVED_CANONICAL_INSTANCE**
  (`Task21.rapidity_shellPathDist`).
-/

noncomputable section

namespace Task21

open Task9 Task10 Task11 Task20

/-! ## §12 : the intrinsic path distance -/

/-- **§12 (definition).**  The set of lengths of admissible shell curves joining `x`
to `y`. -/
def shellPathLengths (x y : Spin) : Set ℝ :=
  {L | ∃ (c c' : ℝ → Spin) (a b : ℝ),
    IsShellCurve c c' a b ∧ c a = x ∧ c b = y ∧ L = Length c' a b}

/-- **§12 (definition).**  The intrinsic path distance: the infimum of the lengths of
admissible shell curves joining the two points. -/
def shellPathDist (x y : Spin) : ℝ := sInf (shellPathLengths x y)

/-- `δ(x,y)` is attained: it is the length of the canonical joining segment (or of the
constant curve, if `x = y`). -/
theorem shellSep_mem_shellPathLengths {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    shellSep x y ∈ shellPathLengths x y := by
  rcases eq_or_ne x y with rfl | hxy
  · exact ⟨fun _ => x, fun _ => 0, 0, 0, isShellCurve_const hx, rfl, rfl,
      by rw [length_const, shellSep_self hx]⟩
  · exact ⟨joinGeo x y, shellGeoVel x (joinDir x y), 0, shellSep x y,
      isShellCurve_joinGeo hx hy, joinGeo_zero x y, joinGeo_shellSep hx hy hxy,
      (length_joinGeo hx hy hxy).symm⟩

/-- `δ(x,y)` is a lower bound for the length of every admissible joining curve: this is
the §9 theorem. -/
theorem shellSep_lowerBound {x y : Spin} :
    ∀ L ∈ shellPathLengths x y, shellSep x y ≤ L := by
  rintro L ⟨c, c', a, b, h, ha, hb, rfl⟩
  exact shellCurve_length_ge h ha hb

/-- **§12 (main theorem).**  `δ(x,y) = arcosh B(x,y)` is the *least* element of the set of
admissible curve lengths — both the lower bound and the attaining curve are proved. -/
theorem shellPath_isLeast {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    IsLeast (shellPathLengths x y) (Real.arcosh (BS x y)) :=
  ⟨shellSep_mem_shellPathLengths hx hy, shellSep_lowerBound⟩

/-- **§12 (boxed result).**

`dist_g(x,y) = arcosh B(x,y)` :

the infimum of the lengths of admissible shell curves from `x` to `y` is exactly
`arcosh B(x,y)`. -/
theorem shellPathDist_eq {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    shellPathDist x y = Real.arcosh (BS x y) :=
  (shellPath_isLeast hx hy).csInf_eq

/-- The same statement in terms of the §4 separation. -/
theorem shellPathDist_eq_shellSep {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    shellPathDist x y = shellSep x y := shellPathDist_eq hx hy

/-! ## §13 : the canonical geodesic is minimizing -/

/-- **§13 (`MINIMIZING_GEODESIC_PROVED`).**  The canonical Task-20 geodesic segment from
`x` to `y` realises the infimum of lengths.  The minimality is *proved* through the
arbitrary-curve lower bound; it is not inferred from the fact that the curve is a
geodesic. -/
theorem joinGeo_minimizing {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y) :
    Length (shellGeoVel x (joinDir x y)) 0 (shellSep x y) = shellPathDist x y ∧
    joinGeo x y 0 = x ∧ joinGeo x y (shellSep x y) = y ∧
    (∀ t : ℝ, covDAlong (joinGeo x y) (deriv (joinGeo x y)) t = 0) := by
  refine ⟨?_, joinGeo_zero x y, joinGeo_shellSep hx hy hxy, fun t => ?_⟩
  · rw [length_joinGeo hx hy hxy, shellPathDist_eq_shellSep hx hy]
  · exact shell_explicit_geodesic' hx (joinDir_mem_tangent hx) t

/-! ## §14 : consistency with the Task-10 rapidity branch -/

/-- **§14.**  On the Task-10 rapidity curve the intrinsic separation is the rapidity
difference. -/
theorem rapidity_shellSep (eta1 eta2 : ℝ) :
    shellSep (rapidityPoint eta1) (rapidityPoint eta2) = |eta1 - eta2| := by
  rw [shellSep, BS_rapidityPoint, ← Real.cosh_abs]
  exact Real.arcosh_cosh (abs_nonneg _)

/-- **§14 (downstream consistency check).**  The intrinsic path distance between two
rapidity points is the rapidity difference.  This is *derived from* the general distance
theorem; it is nowhere used to define or prove it. -/
theorem rapidity_shellPathDist (eta1 eta2 : ℝ) :
    shellPathDist (rapidityPoint eta1) (rapidityPoint eta2) = |eta1 - eta2| := by
  rw [shellPathDist_eq_shellSep (rapidityPoint_mem_shell eta1) (rapidityPoint_mem_shell eta2),
    rapidity_shellSep]

/-- **§14.**  The underlying pairing identity, recorded separately. -/
theorem rapidity_BS (eta1 eta2 : ℝ) :
    BS (rapidityPoint eta1) (rapidityPoint eta2) = Real.cosh (eta1 - eta2) :=
  BS_rapidityPoint eta1 eta2

/-! ## Statuses -/

/-- The status vocabulary of §17. -/
inductive Task21Status
  | provedIntrinsic
  | provedCanonicalInstance
  | notYetFormalized
  | open_
  deriving DecidableEq, Repr

/-- The recorded status of the uniqueness question (§18):  Task 21 proves that the
canonical geodesic is minimizing, and does **not** claim uniqueness of minimizing
geodesics. -/
def minimizingUniquenessStatus : Task21Status := Task21Status.notYetFormalized

theorem minimizingUniquenessStatus_ne_proved :
    minimizingUniquenessStatus ≠ Task21Status.provedIntrinsic := by decide

/-! ## The packaged endpoint -/

/-- **Task 21 (final theorem).**  For all `x,y` on the unit future shell:

* `B(x,y) ≥ 1`, with equality exactly on the diagonal;
* `δ(x,y) = arcosh B(x,y)` is a metric;
* the canonical joining curve is a Task-20 geodesic of unit speed with `γ(0)=x`,
  `γ(δ)=y`, of length exactly `δ`;
* every admissible shell curve joining `x` to `y` has length at least `δ`;
* hence the infimum of the lengths of admissible joining curves equals
  `arcosh B(x,y)`. -/
theorem task21_shell_path_distance :
    (∀ {x y : Spin}, x ∈ Shell → y ∈ Shell → 1 ≤ BS x y) ∧
    (∀ {x y : Spin}, x ∈ Shell → y ∈ Shell → (BS x y = 1 ↔ x = y)) ∧
    (∀ {x y : Spin}, x ∈ Shell → y ∈ Shell → 0 ≤ shellSep x y) ∧
    (∀ {x y : Spin}, x ∈ Shell → y ∈ Shell → (shellSep x y = 0 ↔ x = y)) ∧
    (∀ x y : Spin, shellSep x y = shellSep y x) ∧
    (∀ {x y z : Spin}, x ∈ Shell → y ∈ Shell → z ∈ Shell →
      shellSep x z ≤ shellSep x y + shellSep y z) ∧
    (∀ {x y : Spin}, x ∈ Shell → y ∈ Shell → x ≠ y →
      joinDir x y ∈ TangentAt x ∧
      gMetric (joinDir x y) (joinDir x y) = 1 ∧
      joinGeo x y 0 = x ∧
      joinGeo x y (shellSep x y) = y ∧
      (∀ t : ℝ, gMetric (shellGeoVel x (joinDir x y) t)
        (shellGeoVel x (joinDir x y) t) = 1) ∧
      Length (shellGeoVel x (joinDir x y)) 0 (shellSep x y) = shellSep x y) ∧
    (∀ {c c' : ℝ → Spin} {a b : ℝ} {x y : Spin}, IsShellCurve c c' a b → c a = x →
      c b = y → shellSep x y ≤ Length c' a b) ∧
    (∀ {x y : Spin}, x ∈ Shell → y ∈ Shell →
      shellPathDist x y = Real.arcosh (BS x y)) := by
  have hjoin : ∀ {x y : Spin}, x ∈ Shell → y ∈ Shell → x ≠ y →
      joinDir x y ∈ TangentAt x ∧
      gMetric (joinDir x y) (joinDir x y) = 1 ∧
      joinGeo x y 0 = x ∧
      joinGeo x y (shellSep x y) = y ∧
      (∀ t : ℝ, gMetric (shellGeoVel x (joinDir x y) t)
        (shellGeoVel x (joinDir x y) t) = 1) ∧
      Length (shellGeoVel x (joinDir x y)) 0 (shellSep x y) = shellSep x y := by
    intro x y hx hy hxy
    exact ⟨joinDir_mem_tangent hx, gMetric_joinDir hx hy hxy, joinGeo_zero x y,
      joinGeo_shellSep hx hy hxy, fun t => gMetric_joinGeoVel hx hy hxy t,
      length_joinGeo hx hy hxy⟩
  exact ⟨fun hx hy => BS_ge_one hx hy, fun hx hy => BS_eq_one_iff hx hy,
    fun hx hy => shellSep_nonneg hx hy, fun hx hy => shellSep_eq_zero_iff hx hy,
    shellSep_comm, fun hx hy hz => shellSep_triangle hx hy hz,
    fun hx hy hxy => hjoin hx hy hxy,
    fun h ha hb => shellCurve_length_ge h ha hb, fun hx hy => shellPathDist_eq hx hy⟩

#print axioms BS_ge_one
#print axioms BS_eq_one_iff
#print axioms shellSep_is_metric
#print axioms joinGeo_shellSep
#print axioms length_joinGeo
#print axioms shellCurve_length_ge
#print axioms shellPath_isLeast
#print axioms shellPathDist_eq
#print axioms joinGeo_minimizing
#print axioms rapidity_shellPathDist
#print axioms task21_shell_path_distance

end Task21
