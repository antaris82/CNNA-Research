import Kinematics.CompatibilityImports
import Kinematics.Task20ShellGeodesic

/-!
# Task 20, §§7 and 11 : derivation of the `cosh/sinh` formula inside the two-plane

The explicit curve of `Task20ShellCurve` is *not* postulated because it is the standard
hyperboloid geodesic.  This module derives it: any twice-differentiable curve

`c(t) = f(t) x + h(t) v`

inside the plane `span_ℝ{x,v}` which stays on the shell, satisfies the geodesic equation of
the induced connection and has the initial data `c(0)=x`, `c'(0)=v`, necessarily has
`f = cosh(a·)` and `h = sinh(a·)/a`, i.e. equals `γ_{x,v}`
(`Task20.shell_plane_geodesic_unique`).

The derivation uses only:

* the three plane invariants `B(x,x)=1`, `B(x,v)=0`, `B(v,v)=-a²`;
* the shell constraint `f² - a² h² = 1` and its two derivatives;
* elementary uniqueness for the scalar linear equation `u'' = a² u`
  (`Task20.hyperbolic_ode_unique`, proved from scratch by the two integrating factors
  `e^{∓at}`).

Status of the converse direction: this is *plane* uniqueness.  Uniqueness of geodesics
among arbitrary (a priori non-planar) curves with given initial data is
`GEODESIC_UNIQUENESS_NOT_YET_FORMALIZED`; it requires ODE uniqueness for the ambient
second-order system, which is deliberately not developed here.
-/

noncomputable section

namespace Task20

open Task9 Task10 Task11

/-! ## Elementary uniqueness for `u'' = a² u` -/

/-- If a real function is constant then any of its derivatives is `0`. -/
theorem deriv_eq_zero_of_const {F : ℝ → ℝ} {c d : ℝ} (hF : ∀ t, F t = c) {t : ℝ}
    (hd : HasDerivAt F d t) : d = 0 := by
  have h1 : F = fun _ => c := funext hF
  rw [h1] at hd
  exact hd.unique (hasDerivAt_const t c)

/-- **Scalar uniqueness.**  A solution of `u' = w`, `w' = a² u` with `a ≠ 0` is the
`cosh/sinh` combination fixed by its initial data.  Proved by the two integrating factors
`e^{∓at}`, with no ODE library. -/
theorem hyperbolic_ode_unique {a : ℝ} (ha : a ≠ 0) {u w : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (w t) t) (hw : ∀ t, HasDerivAt w (a ^ 2 * u t) t) (t : ℝ) :
    u t = u 0 * Real.cosh (a * t) + (w 0 / a) * Real.sinh (a * t) := by
  -- the two integrating factors
  have hexp : ∀ (r : ℝ) (s : ℝ), HasDerivAt (fun y : ℝ => Real.exp (r * y))
      (r * Real.exp (r * s)) s := by
    intro r s
    have hlin : HasDerivAt (fun y : ℝ => r * y) r s := by
      simpa using (hasDerivAt_id s).const_mul r
    simpa [mul_comm] using! (Real.hasDerivAt_exp (r * s)).comp s hlin
  have hp : ∀ s : ℝ, HasDerivAt (fun y : ℝ => (w y + a * u y) * Real.exp (-a * y)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ => w y + a * u y) (a ^ 2 * u s + a * w s) s :=
      (hw s).add ((hu s).const_mul a)
    have h2 := h1.mul (hexp (-a) s)
    have : (a ^ 2 * u s + a * w s) * Real.exp (-a * s)
        + (w s + a * u s) * (-a * Real.exp (-a * s)) = 0 := by ring
    rwa [this] at h2
  have hq : ∀ s : ℝ, HasDerivAt (fun y : ℝ => (w y - a * u y) * Real.exp (a * y)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun y : ℝ => w y - a * u y) (a ^ 2 * u s - a * w s) s :=
      (hw s).sub ((hu s).const_mul a)
    have h2 := h1.mul (hexp a s)
    have : (a ^ 2 * u s - a * w s) * Real.exp (a * s)
        + (w s - a * u s) * (a * Real.exp (a * s)) = 0 := by ring
    rwa [this] at h2
  have hpconst : ∀ s : ℝ, (w s + a * u s) * Real.exp (-a * s)
      = (w 0 + a * u 0) * Real.exp (-a * 0) := by
    intro s
    exact is_const_of_deriv_eq_zero (fun y => (hp y).differentiableAt)
      (fun y => (hp y).deriv) s 0
  have hqconst : ∀ s : ℝ, (w s - a * u s) * Real.exp (a * s)
      = (w 0 - a * u 0) * Real.exp (a * 0) := by
    intro s
    exact is_const_of_deriv_eq_zero (fun y => (hq y).differentiableAt)
      (fun y => (hq y).deriv) s 0
  have hP := hpconst t
  have hQ := hqconst t
  simp only [mul_zero, Real.exp_zero, mul_one] at hP hQ
  have hexp_pos : Real.exp (a * t) ≠ 0 := Real.exp_ne_zero _
  -- solve the two linear relations
  have hP' : w t + a * u t = (w 0 + a * u 0) * Real.exp (a * t) := by
    rw [show (-a * t) = -(a * t) by ring, Real.exp_neg] at hP
    field_simp at hP
    linarith [hP]
  have hQ' : w t - a * u t = (w 0 - a * u 0) * Real.exp (-(a * t)) := by
    rw [Real.exp_neg]
    field_simp
    linarith [hQ]
  have hcosh : Real.cosh (a * t) = (Real.exp (a * t) + Real.exp (-(a * t))) / 2 :=
    Real.cosh_eq _
  have hsinh : Real.sinh (a * t) = (Real.exp (a * t) - Real.exp (-(a * t))) / 2 :=
    Real.sinh_eq _
  have key : 2 * a * u t
      = (w 0 + a * u 0) * Real.exp (a * t) - (w 0 - a * u 0) * Real.exp (-(a * t)) := by
    linear_combination hP' - hQ'
  rw [hcosh, hsinh]
  field_simp
  linear_combination key

/-! ## Plane uniqueness -/

/-- `x` and `v` are linearly independent whenever `x` is on the shell and `v` is a nonzero
tangent vector. -/
theorem plane_indep {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) (hv0 : v ≠ 0)
    {r s : ℝ} (h : r • x + s • v = 0) : r = 0 ∧ s = 0 := by
  have hxv : BS x v = 0 := hv
  have hr : r = 0 := by
    have := congrArg (fun z => BS x z) h
    simp only [BS_add_right, BS_smul_right, BS_self_shell hx, hxv, BS_zero_right] at this
    linarith
  refine ⟨hr, ?_⟩
  rw [hr, zero_smul, zero_add] at h
  rcases smul_eq_zero.1 h with hs | hcon
  · exact hs
  · exact absurd hcon hv0

/-- **§§7, 11 (plane uniqueness).**  A curve inside the plane `span{x,v}` which stays on
the shell, is a geodesic of the induced connection and has initial data `(x,v)` is exactly
the explicit curve `γ_{x,v}`. -/
theorem shell_plane_geodesic_unique {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x)
    (hv0 : v ≠ 0) {f h f₁ h₁ f₂ h₂ : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f₁ t) t) (hh : ∀ t, HasDerivAt h (h₁ t) t)
    (hf1 : ∀ t, HasDerivAt f₁ (f₂ t) t) (hh1 : ∀ t, HasDerivAt h₁ (h₂ t) t)
    (hshell : ∀ t, (f t • x + h t • v) ∈ Shell)
    (hgeo : ∀ t, Pr (f t • x + h t • v) (f₂ t • x + h₂ t • v) = 0)
    (hf0 : f 0 = 1) (hh0 : h 0 = 0) (hf10 : f₁ 0 = 0) (hh10 : h₁ 0 = 1) (t : ℝ) :
    f t • x + h t • v = shellGeo x v t := by
  set a := shellSpeed v with hadef
  have hapos : 0 < a := shellSpeed_pos hx hv hv0
  have ha : a ≠ 0 := ne_of_gt hapos
  have hBvv : BS v v = -a ^ 2 := by rw [shellSpeed_sq hx hv]; ring
  -- the shell constraint in the plane
  have hconic : ∀ s : ℝ, f s ^ 2 - a ^ 2 * h s ^ 2 = 1 := by
    intro s
    have h1 : NS (f s • x + h s • v) = 1 := (hshell s).1
    rw [NS_plane hx hv, hBvv] at h1
    linarith [h1]
  -- the geodesic equation gives the two scalar equations `f'' = L f`, `h'' = L h`
  set L : ℝ → ℝ := fun s => f s * f₂ s - a ^ 2 * (h s * h₂ s) with hL
  have hLeq : ∀ s : ℝ, BS (f s • x + h s • v) (f₂ s • x + h₂ s • v) = L s := by
    intro s
    rw [BS_plane, BS_self_shell hx, (hv : BS x v = 0), hBvv, hL]
    ring
  have hscalar : ∀ s : ℝ, f₂ s = L s * f s ∧ h₂ s = L s * h s := by
    intro s
    have h0 := hgeo s
    rw [Pr, hLeq s, sub_eq_zero] at h0
    have h1 : (f₂ s - L s * f s) • x + (h₂ s - L s * h s) • v = 0 := by
      have hrw : (f₂ s - L s * f s) • x + (h₂ s - L s * h s) • v
          = (f₂ s • x + h₂ s • v) - L s • (f s • x + h s • v) := by
        rw [sub_smul, sub_smul, mul_smul, mul_smul, smul_add]
        abel
      rw [hrw, h0, sub_self]
    obtain ⟨e1, e2⟩ := plane_indep hx hv hv0 h1
    exact ⟨by linarith, by linarith⟩
  -- first derivative of the constraint
  have hE : ∀ s : ℝ, f s * f₁ s - a ^ 2 * (h s * h₁ s) = 0 := by
    intro s
    have hd : HasDerivAt (fun y => f y ^ 2 - a ^ 2 * h y ^ 2)
        (2 * f s * f₁ s - a ^ 2 * (2 * h s * h₁ s)) s := by
      have d1 : HasDerivAt (fun y => f y ^ 2) (2 * f s * f₁ s) s := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using! (hf s).pow 2
      have d2 : HasDerivAt (fun y => a ^ 2 * h y ^ 2) (a ^ 2 * (2 * h s * h₁ s)) s := by
        have := ((hh s).pow 2).const_mul (a ^ 2)
        simpa [mul_comm, mul_assoc, mul_left_comm] using this
      exact d1.sub d2
    have := deriv_eq_zero_of_const hconic hd
    linarith
  -- second derivative of the constraint : `L = a² h'² - f'²`
  have hM : ∀ s : ℝ, L s = a ^ 2 * h₁ s ^ 2 - f₁ s ^ 2 := by
    intro s
    have hd : HasDerivAt (fun y => f y * f₁ y - a ^ 2 * (h y * h₁ y))
        ((f₁ s * f₁ s + f s * f₂ s) - a ^ 2 * (h₁ s * h₁ s + h s * h₂ s)) s := by
      have d1 : HasDerivAt (fun y => f y * f₁ y) (f₁ s * f₁ s + f s * f₂ s) s :=
        (hf s).mul (hf1 s)
      have d2 : HasDerivAt (fun y => a ^ 2 * (h y * h₁ y))
          (a ^ 2 * (h₁ s * h₁ s + h s * h₂ s)) s := ((hh s).mul (hh1 s)).const_mul (a ^ 2)
      exact d1.sub d2
    have := deriv_eq_zero_of_const hE hd
    rw [hL]
    nlinarith [this]
  -- `L` is constant, equal to `a²`
  have hLconst : ∀ s : ℝ, L s = a ^ 2 := by
    have hd : ∀ s : ℝ, HasDerivAt (fun y => a ^ 2 * h₁ y ^ 2 - f₁ y ^ 2) 0 s := by
      intro s
      have d1 : HasDerivAt (fun y => a ^ 2 * h₁ y ^ 2) (a ^ 2 * (2 * h₁ s * h₂ s)) s := by
        have := ((hh1 s).pow 2).const_mul (a ^ 2)
        simpa [mul_comm, mul_assoc, mul_left_comm] using this
      have d2 : HasDerivAt (fun y => f₁ y ^ 2) (2 * f₁ s * f₂ s) s := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using! (hf1 s).pow 2
      have hzero : a ^ 2 * (2 * h₁ s * h₂ s) - 2 * f₁ s * f₂ s = 0 := by
        obtain ⟨e1, e2⟩ := hscalar s
        rw [e1, e2]
        linear_combination (-2 * L s) * hE s
      have := d1.sub d2
      rwa [hzero] at this
    have hconst : ∀ s : ℝ, a ^ 2 * h₁ s ^ 2 - f₁ s ^ 2 = a ^ 2 * h₁ 0 ^ 2 - f₁ 0 ^ 2 :=
      fun s => is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
        (fun y => (hd y).deriv) s 0
    intro s
    rw [hM s, hconst s, hf10, hh10]
    ring
  -- the two scalar equations are now linear
  have hfode : ∀ s : ℝ, HasDerivAt f₁ (a ^ 2 * f s) s := by
    intro s
    have := hf1 s
    rwa [(hscalar s).1, hLconst s] at this
  have hhode : ∀ s : ℝ, HasDerivAt h₁ (a ^ 2 * h s) s := by
    intro s
    have := hh1 s
    rwa [(hscalar s).2, hLconst s] at this
  have hfsol : f t = Real.cosh (a * t) := by
    have hsol := hyperbolic_ode_unique ha hf hfode t
    rwa [hf0, hf10, zero_div, zero_mul, one_mul, add_zero] at hsol
  have hhsol : h t = Real.sinh (a * t) / a := by
    have hsol := hyperbolic_ode_unique ha hh hhode t
    rw [hh0, hh10, zero_mul, zero_add] at hsol
    rwa [one_div, inv_mul_eq_div] at hsol
  rw [hfsol, hhsol, shellGeo, ← hadef]

end Task20
