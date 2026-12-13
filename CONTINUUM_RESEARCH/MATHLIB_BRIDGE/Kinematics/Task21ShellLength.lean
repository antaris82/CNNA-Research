import Kinematics.CompatibilityImports
import Kinematics.Task21ShellDistance
import Kinematics.Task20ShellGeodesic

/-!
# Task 21, §§6–8 : the canonical joining geodesic, curve length, and the upper bound

## §6 The canonical joining geodesic

For `x ≠ y` on the shell put `c := B(x,y)` and `d := arcosh c`.  Then `c = cosh d > 1`
and `sinh d = √(c²-1) > 0`, so the vector

`w := (y - c x)/ sinh d`

is defined; it is proved here to be `B`-orthogonal to `x` (hence tangent) and of unit
`g`-length.  Instantiating the Task-20 explicit geodesic at `(x,w)` — whose speed is
`a = 1` — gives `γ(t) = cosh t · x + sinh t · w`, and the computation `γ(d) = y` is a pure
consequence of `cosh d = c`, `sinh d = √(c²-1)`.  Nothing is imported from the standard
hyperboloid model.

## §8 Curve length

`Length` is a project-local interval integral of the `g`-norm of the velocity.  The
admissible curve class (`Task21.IsShellCurve`) is:

* a curve `c : ℝ → 𝒮` and a velocity `c' : ℝ → 𝒮` with `HasDerivAt c (c' t) t` for every
  `t ∈ [a,b]` (two-sided derivative, so `c` is defined and differentiable on a
  neighbourhood of `[a,b]`; only the *shell* condition is imposed on `[a,b]` itself),
* `c t ∈ 𝓗` for `t ∈ [a,b]`,
* `c'` continuous on `[a,b]`.

That is: **C¹ curves**, the weakest class that makes `∫ ‖c'‖_g` an ordinary interval
integral of a continuous function.  (Piecewise-C¹ curves are handled by additivity of the
integral and of the triangle inequality; this is not needed for the theorem below.)

## §7 The upper bound

The joining geodesic is admissible on `[0,d]` and has constant unit speed, so its length
is exactly `d = arcosh B(x,y)`.
-/

noncomputable section

namespace Task21

open Task9 Task10 Task11 Task20

/-! ## §6 : the canonical tangent direction and the joining geodesic -/

/-- **§6 (definition).**  The canonical unit tangent direction at `x` pointing to `y`. -/
def joinDir (x y : Spin) : Spin :=
  (Real.sqrt (BS x y ^ 2 - 1))⁻¹ • (y - BS x y • x)

/-- For distinct shell points `B(x,y) > 1`. -/
theorem BS_gt_one {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y) :
    1 < BS x y :=
  lt_of_le_of_ne (BS_ge_one hx hy) (fun h => hxy ((BS_eq_one_iff hx hy).1 h.symm))

/-- `sinh δ(x,y) > 0` for distinct shell points. -/
theorem sqrt_BS_sq_sub_one_pos {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell)
    (hxy : x ≠ y) : 0 < Real.sqrt (BS x y ^ 2 - 1) := by
  have h := BS_gt_one hx hy hxy
  exact Real.sqrt_pos.2 (by nlinarith)

/-- The unnormalised direction is `B`-orthogonal to `x`. -/
theorem BS_sub_smul_self {x y : Spin} (hx : x ∈ Shell) :
    BS x (y - BS x y • x) = 0 := by
  rw [BS_sub_right, BS_smul_right, BS_self_shell hx, mul_one, sub_self]

/-- **§6 (a).**  `B(x,w) = 0`. -/
theorem BS_joinDir {x y : Spin} (hx : x ∈ Shell) : BS x (joinDir x y) = 0 := by
  rw [joinDir, BS_smul_right, BS_sub_smul_self hx, mul_zero]

/-- **§6 (b).**  `w ∈ T_x𝓗`. -/
theorem joinDir_mem_tangent {x y : Spin} (hx : x ∈ Shell) : joinDir x y ∈ TangentAt x :=
  BS_joinDir hx

/-- The `g`-length of the unnormalised direction is `B(x,y)² - 1`. -/
theorem gMetric_sub_smul_self {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    gMetric (y - BS x y • x) (y - BS x y • x) = BS x y ^ 2 - 1 := by
  rw [gMetric, BS_sub_left, BS_sub_right, BS_sub_right, BS_smul_left, BS_smul_right,
    BS_smul_right, BS_smul_left, BS_self_shell hx, BS_self_shell hy, BS_symm x y]
  ring

/-- Homogeneity of `g` under a common scalar. -/
theorem gMetric_smul_both (r : ℝ) (u v : Spin) :
    gMetric (r • u) (r • v) = r ^ 2 * gMetric u v := by
  simp only [gMetric, BS_smul_left, BS_smul_right]; ring

/-- **§6 (c).**  `g_x(w,w) = 1`. -/
theorem gMetric_joinDir {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y) :
    gMetric (joinDir x y) (joinDir x y) = 1 := by
  have h1 : 1 < BS x y := BS_gt_one hx hy hxy
  have hsq : Real.sqrt (BS x y ^ 2 - 1) ^ 2 = BS x y ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  have hne : BS x y ^ 2 - 1 ≠ 0 := by nlinarith
  rw [joinDir, gMetric_smul_both, gMetric_sub_smul_self hx hy, inv_pow, hsq,
    inv_mul_cancel₀ hne]

/-- **§6 (d).**  The Task-20 speed of the canonical direction is `1`. -/
theorem shellSpeed_joinDir {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y) :
    shellSpeed (joinDir x y) = 1 := by
  have h : -BS (joinDir x y) (joinDir x y) = 1 := gMetric_joinDir hx hy hxy
  rw [shellSpeed, h, Real.sqrt_one]

/-- **§6 (definition).**  The canonical joining curve: the Task-20 explicit geodesic
through `x` in the canonical direction. -/
def joinGeo (x y : Spin) (t : ℝ) : Spin := shellGeo x (joinDir x y) t

/-- The closed form of the joining geodesic (speed `1`). -/
theorem joinGeo_eq {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y) (t : ℝ) :
    joinGeo x y t = Real.cosh t • x + Real.sinh t • joinDir x y := by
  rw [joinGeo, shellGeo, shellSpeed_joinDir hx hy hxy, one_mul, div_one]

/-- **§6.**  `γ(0) = x`. -/
@[simp] theorem joinGeo_zero (x y : Spin) : joinGeo x y 0 = x := shellGeo_zero x _

/-- **§6 (main).**  The joining geodesic reaches `y` exactly at the parameter
`d = arcosh B(x,y)`. -/
theorem joinGeo_shellSep {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y) :
    joinGeo x y (shellSep x y) = y := by
  have hc : Real.cosh (shellSep x y) = BS x y := cosh_shellSep hx hy
  have hs : Real.sinh (shellSep x y) = Real.sqrt (BS x y ^ 2 - 1) := sinh_shellSep hx hy
  have hspos : 0 < Real.sqrt (BS x y ^ 2 - 1) := sqrt_BS_sq_sub_one_pos hx hy hxy
  rw [joinGeo_eq hx hy hxy, hc, hs, joinDir, smul_smul,
    mul_inv_cancel₀ (ne_of_gt hspos), one_smul]
  abel

/-! ## §8 : admissible curves and their length -/

/-- **§8 (admissible curve class).**  A `C¹` curve of the shell over `[a,b]`. -/
structure IsShellCurve (c c' : ℝ → Spin) (a b : ℝ) : Prop where
  /-- the parameter interval is nondegenerate -/
  le : a ≤ b
  /-- the curve lies on the unit future shell -/
  mem : ∀ t ∈ Set.Icc a b, c t ∈ Shell
  /-- `c'` is the derivative of `c` -/
  hasDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt c (c' t) t
  /-- the velocity is continuous: the curve is `C¹` -/
  cont : ContinuousOn c' (Set.Icc a b)

/-- **§8 (definition).**  The Riemannian length of an admissible curve. -/
def Length (c' : ℝ → Spin) (a b : ℝ) : ℝ := ∫ t in a..b, gNorm (c' t)

/-! ## §7 : the joining geodesic has unit speed and length `δ(x,y)` -/

/-- The Task-20 velocity field is continuous. -/
theorem continuous_shellGeoVel (x v : Spin) : Continuous (shellGeoVel x v) := by
  unfold shellGeoVel
  fun_prop

/-- The Task-20 curve is continuous. -/
theorem continuous_shellGeo (x v : Spin) : Continuous (shellGeo x v) := by
  unfold shellGeo
  fun_prop

/-- **§7 (unit speed).**  Along the canonical joining geodesic `g(γ',γ') = 1`. -/
theorem gMetric_joinGeoVel {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y)
    (t : ℝ) :
    gMetric (shellGeoVel x (joinDir x y) t) (shellGeoVel x (joinDir x y) t) = 1 := by
  rw [gMetric_shellGeoVel hx (joinDir_mem_tangent hx), shellSpeed_joinDir hx hy hxy,
    one_pow]

/-- **§7 (unit speed, norm form).** -/
theorem gNorm_joinGeoVel {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y)
    (t : ℝ) : gNorm (shellGeoVel x (joinDir x y) t) = 1 := by
  rw [gNorm, gMetric_joinGeoVel hx hy hxy, Real.sqrt_one]

/-- **§7.**  The canonical joining geodesic is an admissible shell curve on `[0,δ(x,y)]`. -/
theorem isShellCurve_joinGeo {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    IsShellCurve (joinGeo x y) (shellGeoVel x (joinDir x y)) 0 (shellSep x y) where
  le := shellSep_nonneg hx hy
  mem := fun t _ => shellGeo_mem_shell hx (joinDir_mem_tangent hx) t
  hasDeriv := fun t _ => hasDerivAt_shellGeo hx (joinDir_mem_tangent hx) t
  cont := (continuous_shellGeoVel x (joinDir x y)).continuousOn

/-- **§7 (main).**  The length of the canonical joining segment is exactly `δ(x,y)`. -/
theorem length_joinGeo {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y) :
    Length (shellGeoVel x (joinDir x y)) 0 (shellSep x y) = shellSep x y := by
  rw [Length]
  rw [intervalIntegral.integral_congr
    (g := fun _ : ℝ => (1 : ℝ)) (fun t _ => gNorm_joinGeoVel hx hy hxy t)]
  simp

/-- The degenerate case: the constant curve at `x` on the point interval `[0,0]`. -/
theorem isShellCurve_const {x : Spin} (hx : x ∈ Shell) :
    IsShellCurve (fun _ => x) (fun _ => 0) 0 0 where
  le := le_refl 0
  mem := fun _ _ => hx
  hasDeriv := fun t _ => hasDerivAt_const t x
  cont := continuousOn_const

theorem length_const : Length (fun _ => (0 : Spin)) 0 0 = 0 := by simp [Length]

end Task21
