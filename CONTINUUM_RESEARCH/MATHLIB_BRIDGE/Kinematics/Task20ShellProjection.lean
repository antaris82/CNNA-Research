import Kinematics.CompatibilityImports
import Kinematics.Task11HyperbolicMetric

/-!
# Task 20, §4 : the canonical tangential projection of the unit future shell

Baseline (frozen Task 10/11 data, nothing new):

* the carrier `𝒮 = ℝ ⊕ ℝ³` (`Task9.Spin`) with its canonical finite-dimensional real
  structure;
* the intrinsic quadratic form `N = Task9.NS` and its polarization `B = Task9.BS`;
* the unit future shell `𝓗 = Task10.Shell = {x | N x = 1 ∧ x ∈ 𝒞}`;
* the algebraic tangent space `T_x𝓗 = Task11.TangentAt x = x^{⊥B}`;
* the induced metric `g = Task11.gMetric = -B`.

This module derives, from `B(x,x) = 1` alone, the canonical splitting

`z = P_x z + B(x,z) x`,  `P_x z := z - B(x,z) x`,

of an arbitrary ambient vector into a tangential and a normal part, proves the four
required identities and the uniqueness of the decomposition.  No coordinates, no matrices
and no chart are used: only the bilinear form `B` and the vector-space structure of `𝒮`.
-/

noncomputable section

namespace Task20

open Task9 Task10 Task11

/-! ## The normalisation `B(x,x) = 1` on the shell -/

/-- On the shell the ambient vector `x` is `B`-unit: `B(x,x) = N(x) = 1`. -/
theorem BS_self_shell {x : Spin} (hx : x ∈ Shell) : BS x x = 1 := by
  rw [BS_self]; exact hx.1

/-! ## The tangential projection -/

/-- **§4 (definition).**  The canonical tangential projection at `x`, built from `B` only. -/
def Pr (x z : Spin) : Spin := z - BS x z • x

@[simp] theorem Pr_apply (x z : Spin) : Pr x z = z - BS x z • x := rfl

/-- **§4 (a).**  The projected vector is `B`-orthogonal to `x`. -/
theorem BS_Pr {x : Spin} (hx : x ∈ Shell) (z : Spin) : BS x (Pr x z) = 0 := by
  rw [Pr, BS_sub_right, BS_smul_right, BS_self_shell hx, mul_one, sub_self]

/-- **§4 (b).**  The projected vector lies in the tangent space `T_x𝓗 = x^{⊥B}`. -/
theorem Pr_mem_tangent {x : Spin} (hx : x ∈ Shell) (z : Spin) : Pr x z ∈ TangentAt x :=
  BS_Pr hx z

/-- **§4 (c).**  The canonical decomposition into tangential and normal parts. -/
theorem Pr_decomposition (x z : Spin) : z = Pr x z + BS x z • x := by
  rw [Pr]; abel

/-- **§4 (d).**  The projection is the identity on tangent vectors. -/
theorem Pr_of_mem_tangent {x v : Spin} (hv : v ∈ TangentAt x) : Pr x v = v := by
  have : BS x v = 0 := hv
  rw [Pr, this, zero_smul, sub_zero]

/-- **§4 (uniqueness).**  The splitting `z = w + c • x` with `w` tangent at `x` is unique;
its parts are necessarily `w = P_x z` and `c = B(x,z)`. -/
theorem Pr_unique {x z w : Spin} (hx : x ∈ Shell) {c : ℝ} (hw : w ∈ TangentAt x)
    (h : z = w + c • x) : w = Pr x z ∧ c = BS x z := by
  have hc : BS x z = c := by
    rw [h, BS_add_right, BS_smul_right, BS_self_shell hx, mul_one, (hw : BS x w = 0), zero_add]
  refine ⟨?_, hc.symm⟩
  rw [Pr, hc, h]
  abel

/-- **§4 (idempotence).**  `P_x` is a projection. -/
theorem Pr_idem {x : Spin} (hx : x ∈ Shell) (z : Spin) : Pr x (Pr x z) = Pr x z :=
  Pr_of_mem_tangent (Pr_mem_tangent hx z)

/-! ## Linearity of the projection in the ambient argument -/

@[simp] theorem Pr_zero (x : Spin) : Pr x 0 = 0 := by simp [Pr, BS_zero_right]

theorem Pr_add (x z w : Spin) : Pr x (z + w) = Pr x z + Pr x w := by
  simp only [Pr, BS_add_right, add_smul]
  abel

theorem Pr_smul (r : ℝ) (x z : Spin) : Pr x (r • z) = r • Pr x z := by
  simp only [Pr, BS_smul_right, smul_sub, smul_smul]

theorem Pr_sub (x z w : Spin) : Pr x (z - w) = Pr x z - Pr x w := by
  simp only [Pr, BS_sub_right, sub_smul]
  abel

/-- The projection kills the normal direction. -/
@[simp] theorem Pr_self {x : Spin} (hx : x ∈ Shell) : Pr x x = 0 := by
  rw [Pr, BS_self_shell hx, one_smul, sub_self]

/-- Any multiple of the normal direction is killed. -/
theorem Pr_smul_self {x : Spin} (hx : x ∈ Shell) (r : ℝ) : Pr x (r • x) = 0 := by
  rw [Pr_smul, Pr_self hx, smul_zero]

/-- **§4 (pairing).**  `B(P_x z, w) = B(z,w)` whenever `w` is tangent at `x`:  the induced
metric does not see the normal part. -/
theorem BS_Pr_left {x w : Spin} (hw : w ∈ TangentAt x) (z : Spin) :
    BS (Pr x z) w = BS z w := by
  have hxw : BS x w = 0 := hw
  rw [Pr, BS_sub_left, BS_smul_left, hxw, mul_zero, sub_zero]

/-- The same statement for the induced metric `g = -B`. -/
theorem gMetric_Pr_left {x w : Spin} (hw : w ∈ TangentAt x) (z : Spin) :
    gMetric (Pr x z) w = gMetric z w := by
  rw [gMetric, gMetric, BS_Pr_left hw]

end Task20
