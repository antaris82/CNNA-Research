import Kinematics.CompatibilityImports
import Kinematics.Task20ShellProjection

/-!
# Task 20, §§7–9 : the explicit intrinsic curve in the two-plane `span{x,v}`

Given a shell point `x ∈ 𝓗` and a tangent vector `v ∈ T_x𝓗 = x^{⊥B}`, the only data
available in the two-dimensional plane `span_ℝ{x,v}` are the three numbers

`B(x,x) = 1`,  `B(x,v) = 0`,  `B(v,v) = -a²`,   `a := √(-B(v,v)) = √(g_x(v,v))`.

The restriction of `N` to the plane is therefore the conic `N(r x + s v) = r² - a² s²`
(`Task20.NS_plane`), and the shell trace in the plane is the branch `r² - a² s² = 1`,
`r > 0`.  The curve

`γ_{x,v}(t) = cosh(a t) x + (sinh(a t)/a) v`

is precisely the unit-speed rational parametrisation of that branch produced by the plane
data: this is the *derivation* of the formula from the inherited bilinear form, not an
import of the standard hyperboloid geodesic.  For `v = 0` (hence `a = 0`, and `sinh 0 / 0 =
0` in Lean's convention) the formula degenerates to the constant curve `γ ≡ x`, so a single
definition covers both cases.

Proved here:

* `Task20.shellGeo_mem_shell` — the curve stays on the shell (§8), including the
  future-component statement, which is obtained from the intrinsic characterisation
  `Task10.mem_shell_iff` of the shell inside the Task-9 square cone;
* `Task20.shellGeo_zero`, `Task20.hasDerivAt_shellGeo` — the initial conditions (§9);
* `Task20.hasDerivAt_shellGeoVel` — the ambient second derivative `γ'' = a² γ`, i.e. the
  acceleration is purely normal with the exact coefficient `a² = g_x(v,v)` (§9).
-/

noncomputable section

namespace Task20

open Task9 Task10 Task11

/-! ## Plane algebra -/

/-- The `B`-form of two vectors of the plane `span{x,v}`, in terms of the three plane
invariants `B(x,x)`, `B(x,v)`, `B(v,v)`. -/
theorem BS_plane (x v : Spin) (r s p q : ℝ) :
    BS (r • x + s • v) (p • x + q • v)
      = r * p * BS x x + (r * q + s * p) * BS x v + s * q * BS v v := by
  rw [BS_add_left, BS_add_right, BS_add_right, BS_smul_left, BS_smul_left, BS_smul_left,
    BS_smul_left, BS_smul_right, BS_smul_right, BS_smul_right, BS_smul_right,
    BS_symm v x]
  ring

/-- **§7 (the conic in the plane).**  With `B(x,x)=1`, `B(x,v)=0`, `B(v,v)=-a²`, the
restriction of `N` to `span{x,v}` is the conic `r² - a² s²`. -/
theorem NS_plane {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (r s : ℝ) :
    NS (r • x + s • v) = r ^ 2 - s ^ 2 * (-BS v v) := by
  rw [← BS_self, BS_plane, BS_self_shell hx, (hv : BS x v = 0)]
  ring

/-! ## The speed and the curve -/

/-- The intrinsic speed `a = √(g_x(v,v)) = √(-B(v,v))`. -/
def shellSpeed (v : Spin) : ℝ := Real.sqrt (-BS v v)

theorem shellSpeed_nonneg (v : Spin) : 0 ≤ shellSpeed v := Real.sqrt_nonneg _

/-- On the tangent space `-B` is nonnegative, so `a² = -B(v,v) = g_x(v,v)` exactly. -/
theorem shellSpeed_sq {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) :
    shellSpeed v ^ 2 = -BS v v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [shellSpeed, BS_zero_right]
  · exact Real.sq_sqrt (le_of_lt (tangent_pos_definite hx hv hv0))

theorem shellSpeed_pos {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (hv0 : v ≠ 0) :
    0 < shellSpeed v :=
  Real.sqrt_pos.2 (tangent_pos_definite hx hv hv0)

@[simp] theorem shellSpeed_zero : shellSpeed 0 = 0 := by simp [shellSpeed, BS_zero_right]

/-- **§7 (definition).**  The explicit intrinsic curve through `x` with velocity `v`,
living in the plane `span_ℝ{x,v}`. -/
def shellGeo (x v : Spin) (t : ℝ) : Spin :=
  Real.cosh (shellSpeed v * t) • x + (Real.sinh (shellSpeed v * t) / shellSpeed v) • v

/-- The velocity field of the curve, in closed form. -/
def shellGeoVel (x v : Spin) (t : ℝ) : Spin :=
  (shellSpeed v * Real.sinh (shellSpeed v * t)) • x + Real.cosh (shellSpeed v * t) • v

/-- For `v = 0` the curve is the constant curve. -/
theorem shellGeo_of_zero (x : Spin) (t : ℝ) : shellGeo x 0 t = x := by
  simp [shellGeo]

/-- **§12.**  The curve lies in the real two-plane spanned by `x` and `v`. -/
theorem shellGeo_mem_span (x v : Spin) (t : ℝ) :
    shellGeo x v t ∈ Submodule.span ℝ ({x, v} : Set Spin) := by
  rw [Submodule.mem_span_pair]
  exact ⟨_, _, rfl⟩

/-! ## §8 : shell preservation -/

/-- The norm of the curve is constantly `1`. -/
theorem NS_shellGeo {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (t : ℝ) :
    NS (shellGeo x v t) = 1 := by
  set a := shellSpeed v with ha
  rw [shellGeo, NS_plane hx hv, ← shellSpeed_sq hx hv, ← ha]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [ha]
  · have hapos : 0 < a := shellSpeed_pos hx hv hv0
    have : (Real.sinh (a * t) / a) ^ 2 * a ^ 2 = Real.sinh (a * t) ^ 2 := by
      field_simp
    rw [this]
    exact Real.cosh_sq_sub_sinh_sq _

/-- A tangent vector at a shell point obeys `v₀² ≤ a² (x₀² - 1)`, where the subscript `0`
denotes the first (unit-direction) component.  This is the intrinsic Cauchy–Schwarz bound
that forces the curve to stay in the *same* component of the shell. -/
theorem tangent_fst_sq_le {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) :
    v.1 ^ 2 ≤ shellSpeed v ^ 2 * (x.1 ^ 2 - 1) := by
  have hnorm : x.1 ^ 2 - sip x.2 x.2 = 1 := hx.1
  have horth : x.1 * v.1 - sip x.2 v.2 = 0 := by
    have h : BS x v = 0 := hv
    rwa [BS_eq] at h
  have hspeed : shellSpeed v ^ 2 = sip v.2 v.2 - v.1 ^ 2 := by
    rw [shellSpeed_sq hx hv, BS_eq]; ring
  have hcs : (sip x.2 v.2) ^ 2 ≤ sip x.2 x.2 * sip v.2 v.2 := sip_cauchy _ _
  have hxv : sip x.2 v.2 = x.1 * v.1 := by linarith
  have hxx : sip x.2 x.2 = x.1 ^ 2 - 1 := by linarith
  rw [hxv, hxx] at hcs
  rw [hspeed]
  nlinarith [hcs]

/-- **§8 (future component).**  The curve stays in the future component: its
unit-direction component stays strictly positive.  The argument is not `cosh t > 0`: it is
the intrinsic Cauchy–Schwarz bound of `tangent_fst_sq_le` together with
`cosh² - sinh² = 1`. -/
theorem shellGeo_fst_pos {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (t : ℝ) :
    0 < (shellGeo x v t).1 := by
  set a := shellSpeed v with ha
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [shellGeo_of_zero]; exact shell_fst_pos hx
  · have hapos : 0 < a := shellSpeed_pos hx hv hv0
    have hx0 : 0 < x.1 := shell_fst_pos hx
    have hx1 : 1 ≤ x.1 ^ 2 := by
      have hnorm : x.1 ^ 2 - sip x.2 x.2 = 1 := hx.1
      nlinarith [sip_self_nonneg x.2]
    have hbound : v.1 ^ 2 ≤ a ^ 2 * (x.1 ^ 2 - 1) := tangent_fst_sq_le hx hv
    have hch : Real.cosh (a * t) ^ 2 - Real.sinh (a * t) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    have hcpos : 0 < Real.cosh (a * t) := Real.cosh_pos _
    have hfst : (shellGeo x v t).1
        = Real.cosh (a * t) * x.1 + (Real.sinh (a * t) / a) * v.1 := rfl
    rw [hfst]
    -- `|sinh (a t) v₀ / a| < cosh (a t) x₀`
    have hsq : (Real.sinh (a * t) / a * v.1) ^ 2
        < (Real.cosh (a * t) * x.1) ^ 2 := by
      have h1 : (Real.sinh (a * t) / a * v.1) ^ 2
          = Real.sinh (a * t) ^ 2 * v.1 ^ 2 / a ^ 2 := by
        field_simp
      have h2 : Real.sinh (a * t) ^ 2 * v.1 ^ 2 / a ^ 2
          ≤ Real.sinh (a * t) ^ 2 * (x.1 ^ 2 - 1) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Real.sinh (a * t))]
      have h3 : Real.sinh (a * t) ^ 2 * (x.1 ^ 2 - 1) < (Real.cosh (a * t) * x.1) ^ 2 := by
        nlinarith [hch, hcpos, hx1]
      rw [h1]
      exact lt_of_le_of_lt h2 h3
    by_contra hcon
    push Not at hcon
    nlinarith [hsq, mul_pos hcpos hx0]

/-- **§8 (main).**  The curve stays on the unit future shell.  Membership is decided by the
intrinsic criterion `Task10.mem_shell_iff`, itself derived from the Task-9 square cone. -/
theorem shellGeo_mem_shell {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (t : ℝ) :
    shellGeo x v t ∈ Shell := by
  rw [mem_shell_iff]
  refine ⟨shellGeo_fst_pos hx hv t, ?_⟩
  have := NS_shellGeo hx hv t
  rwa [NS_def] at this

/-! ## §9 : initial conditions and derivatives -/

/-- **§9.**  `γ(0) = x`. -/
@[simp] theorem shellGeo_zero (x v : Spin) : shellGeo x v 0 = x := by
  simp [shellGeo]

/-- **§9.**  The derivative of the curve is `γ'(t) = a sinh(at) x + cosh(at) v`; in
particular `γ'(0) = v`. -/
theorem hasDerivAt_shellGeo {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (t : ℝ) :
    HasDerivAt (shellGeo x v) (shellGeoVel x v t) t := by
  set a := shellSpeed v with ha
  rcases eq_or_ne v 0 with rfl | hv0
  · have hfun : shellGeo x 0 = fun _ : ℝ => x := funext fun s => shellGeo_of_zero x s
    have hvel : shellGeoVel x 0 t = 0 := by
      simp [shellGeoVel]
    rw [hfun, hvel]
    exact hasDerivAt_const t x
  · have hapos : 0 < a := shellSpeed_pos hx hv hv0
    have hlin : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h1 : HasDerivAt (fun s : ℝ => Real.cosh (a * s))
        (Real.sinh (a * t) * a) t := (Real.hasDerivAt_cosh (a * t)).comp t hlin
    have h2 : HasDerivAt (fun s : ℝ => Real.sinh (a * s) / a)
        (Real.cosh (a * t) * a / a) t := by
      exact (((Real.hasDerivAt_sinh (a * t)).comp t hlin)).div_const a
    have h1' : HasDerivAt (fun s : ℝ => Real.cosh (a * s) • x)
        ((Real.sinh (a * t) * a) • x) t := h1.smul_const x
    have h2' : HasDerivAt (fun s : ℝ => (Real.sinh (a * s) / a) • v)
        ((Real.cosh (a * t) * a / a) • v) t := h2.smul_const v
    have := h1'.add h2'
    have hcoef : Real.cosh (a * t) * a / a = Real.cosh (a * t) := by
      field_simp
    rw [hcoef, mul_comm (Real.sinh (a * t)) a] at this
    exact this

/-- **§9.**  `γ'(0) = v`. -/
@[simp] theorem shellGeoVel_zero (x v : Spin) : shellGeoVel x v 0 = v := by
  simp [shellGeoVel]

/-- **§9 (ambient acceleration).**  `γ''(t) = a² γ(t)`: the ambient acceleration is normal
to the shell, with the exact coefficient `a² = g_x(v,v)` fixed by the present conventions
(`B(x,x) = +1`, `g = -B`). -/
theorem hasDerivAt_shellGeoVel {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x)
    (t : ℝ) :
    HasDerivAt (shellGeoVel x v) (shellSpeed v ^ 2 • shellGeo x v t) t := by
  set a := shellSpeed v with ha
  rcases eq_or_ne v 0 with rfl | hv0
  · have hfun : shellGeoVel x 0 = fun _ : ℝ => (0 : Spin) := by
      funext s; simp [shellGeoVel]
    have htarget : a ^ 2 • shellGeo x 0 t = 0 := by
      simp [ha]
    rw [hfun, htarget]
    exact hasDerivAt_const t 0
  · have hapos : 0 < a := shellSpeed_pos hx hv hv0
    have hlin : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h1 : HasDerivAt (fun s : ℝ => a * Real.sinh (a * s))
        (a * (Real.cosh (a * t) * a)) t :=
      (((Real.hasDerivAt_sinh (a * t)).comp t hlin)).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => Real.cosh (a * s))
        (Real.sinh (a * t) * a) t := (Real.hasDerivAt_cosh (a * t)).comp t hlin
    have h1' : HasDerivAt (fun s : ℝ => (a * Real.sinh (a * s)) • x)
        ((a * (Real.cosh (a * t) * a)) • x) t := h1.smul_const x
    have h2' : HasDerivAt (fun s : ℝ => Real.cosh (a * s) • v)
        ((Real.sinh (a * t) * a) • v) t := h2.smul_const v
    have hsum := h1'.add h2'
    have htarget : a ^ 2 • shellGeo x v t
        = (a * (Real.cosh (a * t) * a)) • x + (Real.sinh (a * t) * a) • v := by
      rw [shellGeo, ← ha, smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; ring
      · congr 1; field_simp
    rw [htarget]
    exact hsum

/-- **§9 (velocity is tangent).**  `γ'(t) ∈ T_{γ(t)}𝓗` for every `t`. -/
theorem shellGeoVel_mem_tangent {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x)
    (t : ℝ) : shellGeoVel x v t ∈ TangentAt (shellGeo x v t) := by
  set a := shellSpeed v with ha
  show BS (shellGeo x v t) (shellGeoVel x v t) = 0
  rw [shellGeo, shellGeoVel, ← ha, BS_plane, BS_self_shell hx, (hv : BS x v = 0),
    ← neg_neg (BS v v), ← shellSpeed_sq hx hv, ← ha]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [ha]
  · have hapos : 0 < a := shellSpeed_pos hx hv hv0
    field_simp
    ring

/-- The speed is constant along the curve: `g(γ',γ') = a²`. -/
theorem gMetric_shellGeoVel {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (t : ℝ) :
    gMetric (shellGeoVel x v t) (shellGeoVel x v t) = shellSpeed v ^ 2 := by
  set a := shellSpeed v with ha
  rw [gMetric, shellGeoVel, ← ha, BS_plane, BS_self_shell hx, (hv : BS x v = 0),
    ← neg_neg (BS v v), ← shellSpeed_sq hx hv, ← ha]
  have := Real.cosh_sq_sub_sinh_sq (a * t)
  nlinarith [this]

end Task20
