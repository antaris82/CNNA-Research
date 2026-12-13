import Kinematics.CompatibilityImports
import Kinematics.Task20ShellProjection

/-!
# Task 21, §3 : intrinsic separation of two points of the unit future shell

The whole of Task 21 rests on the elementary but indispensable inequality

`B(x,y) ≥ 1`  for `x,y ∈ 𝓗`,

with equality exactly on the diagonal.  Only the already derived data are used:

* the intrinsic quadratic form `N = Task9.NS` and its polarization `B = Task9.BS`;
* the intrinsic description of the shell `Task10.mem_shell_iff`
  (`0 < x₀` and `x₀² - ⟨x⃗,x⃗⟩ = 1`);
* the Cauchy–Schwarz inequality `Task10.sip_cauchy` for the primitive Euclidean form.

No hyperboloid model, no comparison layer and no hyperbolic-geometry input is used.

Also proved here: the tangential Cauchy–Schwarz inequality for the induced positive
definite metric `g = -B` on `T_x𝓗`, which is the analytic engine of both the triangle
inequality (§5) and the lower bound for curve lengths (§9).
-/

noncomputable section

namespace Task21

open Task9 Task10 Task11 Task20

/-! ## §3 : `B(x,y) ≥ 1` on the shell -/

/-- On the shell the first (unit-direction) component is at least `1`. -/
theorem shell_fst_ge_one {x : Spin} (hx : x ∈ Shell) : 1 ≤ x.1 := by
  rw [mem_shell_iff] at hx
  nlinarith [sip_self_nonneg x.2, hx.1, hx.2]

/-- **§3 (main inequality).**  Two points of the unit future shell satisfy `B(x,y) ≥ 1`. -/
theorem BS_ge_one {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) : 1 ≤ BS x y := by
  have hx1 : 1 ≤ x.1 := shell_fst_ge_one hx
  have hy1 : 1 ≤ y.1 := shell_fst_ge_one hy
  have hxn : x.1 ^ 2 - sip x.2 x.2 = 1 := hx.1
  have hyn : y.1 ^ 2 - sip y.2 y.2 = 1 := hy.1
  have hcs : (sip x.2 y.2) ^ 2 ≤ sip x.2 x.2 * sip y.2 y.2 := sip_cauchy _ _
  rw [BS_eq]
  nlinarith [hcs, sq_nonneg (x.1 - y.1), sq_nonneg (x.1 * y.1 - 1),
    mul_le_mul hx1 hy1 (by linarith) (by linarith : (0:ℝ) ≤ x.1)]

/-- The strict positivity that lets `arcosh` monotonicity be applied. -/
theorem BS_pos {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) : 0 < BS x y :=
  lt_of_lt_of_le zero_lt_one (BS_ge_one hx hy)

/-- **§3 (equality case).**  `B(x,y) = 1` exactly on the diagonal. -/
theorem BS_eq_one_iff {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    BS x y = 1 ↔ x = y := by
  constructor
  · intro h
    have hx1 : 1 ≤ x.1 := shell_fst_ge_one hx
    have hy1 : 1 ≤ y.1 := shell_fst_ge_one hy
    have hxn : x.1 ^ 2 - sip x.2 x.2 = 1 := hx.1
    have hyn : y.1 ^ 2 - sip y.2 y.2 = 1 := hy.1
    have hcs : (sip x.2 y.2) ^ 2 ≤ sip x.2 x.2 * sip y.2 y.2 := sip_cauchy _ _
    have hB : x.1 * y.1 - sip x.2 y.2 = 1 := by rw [BS_eq] at h; exact h
    -- equality forces the two first components to agree
    have hfst : x.1 = y.1 := by nlinarith [hcs, sq_nonneg (x.1 - y.1)]
    -- and then the spatial parts have vanishing difference
    have hsnd : sip (x.2 - y.2) (x.2 - y.2) = 0 := by
      have hexp : sip (x.2 - y.2) (x.2 - y.2)
          = sip x.2 x.2 - 2 * sip x.2 y.2 + sip y.2 y.2 := by
        simp only [sip, Pi.sub_apply]; ring
      rw [hexp]
      nlinarith [hfst]
    have := sip_self_eq_zero hsnd
    exact Prod.ext hfst (by have := sub_eq_zero.1 this; exact this)
  · rintro rfl
    exact BS_self_shell hx

/-! ## The tangential Cauchy–Schwarz inequality -/

/-- `g = -B` is positive semidefinite on the tangent space (the definite version
`Task11.tangent_pos_definite` excludes `v = 0`). -/
theorem gMetric_nonneg {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) :
    0 ≤ gMetric v v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [gMetric, BS_zero_right]
  · exact le_of_lt (tangent_pos_definite hx hv hv0)

/-- **Tangential Cauchy–Schwarz.**  For `u,v ∈ T_x𝓗` one has `g(u,v)² ≤ g(u,u) g(v,v)`.
This is the only place where positive definiteness of `-B` on the tangent space is used. -/
theorem tangent_cauchy_schwarz {x u v : Spin} (hx : x ∈ Shell) (hu : u ∈ TangentAt x)
    (hv : v ∈ TangentAt x) : gMetric u v ^ 2 ≤ gMetric u u * gMetric v v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [gMetric, BS_zero_right]
  · have hvv : 0 < gMetric v v := tangent_pos_definite hx hv hv0
    set r : ℝ := -(gMetric u v / gMetric v v) with hr
    have hmem : u + r • v ∈ TangentAt x := (TangentAt x).add_mem hu ((TangentAt x).smul_mem r hv)
    have hnn : 0 ≤ gMetric (u + r • v) (u + r • v) := gMetric_nonneg hx hmem
    have hexp : gMetric (u + r • v) (u + r • v)
        = gMetric u u + 2 * r * gMetric u v + r ^ 2 * gMetric v v := by
      simp only [gMetric, BS_add_left, BS_add_right, BS_smul_left, BS_smul_right,
        BS_symm v u]
      ring
    rw [hexp, hr] at hnn
    have hne : gMetric v v ≠ 0 := ne_of_gt hvv
    field_simp at hnn
    nlinarith [hnn, hvv]

/-- The `g`-norm of a tangent vector. -/
def gNorm (v : Spin) : ℝ := Real.sqrt (gMetric v v)

theorem gNorm_nonneg (v : Spin) : 0 ≤ gNorm v := Real.sqrt_nonneg _

theorem gNorm_sq {x v : Spin} (hx : x ∈ Shell) (hv : v ∈ TangentAt x) :
    gNorm v ^ 2 = gMetric v v := Real.sq_sqrt (gMetric_nonneg hx hv)

/-- The Cauchy–Schwarz inequality in the form used later: `|g(u,v)| ≤ ‖u‖_g ‖v‖_g`. -/
theorem abs_gMetric_le {x u v : Spin} (hx : x ∈ Shell) (hu : u ∈ TangentAt x)
    (hv : v ∈ TangentAt x) : |gMetric u v| ≤ gNorm u * gNorm v := by
  have h := tangent_cauchy_schwarz hx hu hv
  have h1 : |gMetric u v| = Real.sqrt (gMetric u v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, gNorm, gNorm, ← Real.sqrt_mul (gMetric_nonneg hx hu)]
  exact Real.sqrt_le_sqrt h

end Task21
