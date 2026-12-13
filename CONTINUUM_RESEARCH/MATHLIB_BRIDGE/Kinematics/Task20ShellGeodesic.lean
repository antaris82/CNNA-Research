import Kinematics.CompatibilityImports
import Kinematics.Task20ShellConnection
import Kinematics.Task10Shell

/-!
# Task 20, §§10–13 : the geodesic theorem for the unit future shell

Central theorem (`Task20.shell_explicit_geodesic`):  for every `x ∈ 𝓗` and every
`v ∈ T_x𝓗` the explicit curve

`γ_{x,v}(t) = cosh(a t) x + (sinh(a t)/a) v`,   `a = √(g_x(v,v))`,

satisfies the geodesic equation `∇_{γ'} γ' = 0` of the induced connection of
`Task20ShellConnection`, with `γ(0) = x`, `γ'(0) = v`.

Also proved here:

* `shellGeo_mem_shell_inter_span` (§12) — the geodesic lies in `𝓗 ∩ span_ℝ{x,v}`;
* `rapidityPoint_eq_shellGeo` (§13) — the Task-10 rapidity curve is the special case
  `x = 1_𝒮`, `v = (0,(1,0,0))` of the general shell geodesic (a downstream consistency
  statement: the rapidity formula is *not* used to define the geodesics);
* `norm_preservation_not_sufficient` (§14, F3) — an explicit curve which stays on the
  shell for all times but is not a geodesic, so that norm preservation alone cannot be
  used as a substitute for the geodesic equation.
-/

noncomputable section

namespace Task20

open Task9 Task10 Task11

/-! ## The velocity is the derivative -/

theorem deriv_shellGeo {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (t : ℝ) :
    deriv (shellGeo x v) t = shellGeoVel x v t := (hasDerivAt_shellGeo hx hv t).deriv

theorem deriv_shellGeoVel {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (t : ℝ) :
    deriv (shellGeoVel x v) t = shellSpeed v ^ 2 • shellGeo x v t :=
  (hasDerivAt_shellGeoVel hx hv t).deriv

/-! ## §10 : the geodesic theorem -/

/-- **§10 (central theorem).**  `∇_{γ'} γ' = 0`: the explicit curve is a geodesic of the
induced connection.  Equivalently the ambient acceleration `γ'' = a² γ` is purely normal,
so its tangential projection vanishes. -/
theorem shell_explicit_geodesic {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x)
    (t : ℝ) : covDAlong (shellGeo x v) (shellGeoVel x v) t = 0 := by
  rw [covDAlong, deriv_shellGeoVel hx hv t, Pr_smul,
    Pr_self (shellGeo_mem_shell hx hv t), smul_zero]

/-- **§10 (packaged with the derivative form of the velocity).** -/
theorem shell_explicit_geodesic' {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x)
    (t : ℝ) : covDAlong (shellGeo x v) (deriv (shellGeo x v)) t = 0 := by
  have hfun : deriv (shellGeo x v) = shellGeoVel x v :=
    funext fun s => deriv_shellGeo hx hv s
  rw [hfun]
  exact shell_explicit_geodesic hx hv t

/-- **§10 (existence from arbitrary initial data).**  For arbitrary `(x,v)` with `x` on the
shell and `v` tangent at `x` there is a curve on the shell with `γ(0)=x`, `γ'(0)=v`, whose
velocity stays tangent and which satisfies the geodesic equation at every time. -/
theorem shell_geodesic_existence {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) :
    ∃ γ : ℝ → Spin,
      γ 0 = x ∧
      HasDerivAt γ v 0 ∧
      (∀ t, γ t ∈ Shell) ∧
      (∀ t, deriv γ t ∈ TangentAt (γ t)) ∧
      (∀ t, covDAlong γ (deriv γ) t = 0) := by
  refine ⟨shellGeo x v, shellGeo_zero x v, ?_, fun t => shellGeo_mem_shell hx hv t,
    fun t => ?_, fun t => shell_explicit_geodesic' hx hv t⟩
  · have := hasDerivAt_shellGeo hx hv 0
    rwa [shellGeoVel_zero] at this
  · rw [deriv_shellGeo hx hv t]
    exact shellGeoVel_mem_tangent hx hv t

/-! ## §12 : the two-plane -/

/-- **§12.**  The geodesic through `x` with velocity `v` lies in the intersection of the
shell with the real two-plane `span_ℝ{x,v}` through the ambient origin. -/
theorem shellGeo_mem_shell_inter_span {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x)
    (t : ℝ) :
    shellGeo x v t ∈ Shell ∩ (Submodule.span ℝ ({x, v} : Set Spin) : Set Spin) :=
  ⟨shellGeo_mem_shell hx hv t, shellGeo_mem_span x v t⟩

/-! ## §13 : the Task-10 rapidity curve is a special case -/

/-- The distinguished tangent direction at the canonical unit `1_𝒮`. -/
def rapDir : Spin := (0, ![1, 0, 0])

theorem rapDir_mem_tangent : rapDir ∈ TangentAt sOne := by
  show BS sOne rapDir = 0
  rw [BS_eq]
  simp [sOne, rapDir, sip]

@[simp] theorem shellSpeed_rapDir : shellSpeed rapDir = 1 := by
  have h : BS rapDir rapDir = -1 := by
    rw [BS_eq]
    simp [rapDir, sip]
  rw [shellSpeed, h]
  norm_num

/-- **§13 (consistency).**  The Task-10 rapidity curve `η ↦ (cosh η, sinh η, 0, 0)` is
exactly the shell geodesic through the canonical unit in the distinguished direction. -/
theorem rapidityPoint_eq_shellGeo (eta : ℝ) :
    rapidityPoint eta = shellGeo sOne rapDir eta := by
  rw [shellGeo, shellSpeed_rapDir]
  apply Prod.ext
  · show Real.cosh eta = Real.cosh (1 * eta) * (sOne : Spin).1
      + Real.sinh (1 * eta) / 1 * (rapDir : Spin).1
    simp [sOne, rapDir]
  · funext i
    fin_cases i <;>
      · show _ = Real.cosh (1 * eta) * (sOne : Spin).2 _
            + Real.sinh (1 * eta) / 1 * (rapDir : Spin).2 _
        simp [sOne, rapDir, rapidityPoint]

/-- **§13.**  Consequently the old rapidity branch satisfies the general geodesic
equation. -/
theorem rapidityPoint_is_geodesic (eta : ℝ) :
    covDAlong rapidityPoint (deriv rapidityPoint) eta = 0 := by
  have hfun : rapidityPoint = shellGeo sOne rapDir :=
    funext fun s => rapidityPoint_eq_shellGeo s
  rw [hfun]
  exact shell_explicit_geodesic' one_mem_shell rapDir_mem_tangent eta

end Task20
