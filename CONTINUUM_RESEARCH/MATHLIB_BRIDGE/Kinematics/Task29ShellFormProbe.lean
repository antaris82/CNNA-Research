import Kinematics.CompatibilityImports
import Kinematics.Task21ShellDistance

/-!
# Task 29 — probe 2: does the shell distance determine `B_𝒮`?  (issue C)

Task 28 recorded, as reconvergence **R8**, the *unformalized* claim that the bilinear form
`B_𝒮` is recoverable from the intrinsic shell distance `d_H` via `B = cosh d_H`, "extended by
positive scaling of the cone and polarization".

The audit of Task 29 finds that the proposed extension argument is **not** the right one:
positive scaling of `𝓗` sweeps out only the open future cone, so no spacelike vector, no
null vector, no zero vector and no past-directed vector is reached that way.  The correct
argument is different and elementary: `𝓗` **spans** the carrier, so a bilinear form is
already determined by its restriction to `𝓗 × 𝓗`.

This module proves that:

* `Task29.span_shell_eq_top` : `span ℝ 𝓗 = ⊤`;
* `Task29.bilin_eq_of_eq_on_shell` : two bilinear forms agreeing on `𝓗 × 𝓗` are equal;
* `Task29.BS_determined_by_shell_distance` : any bilinear form whose values on `𝓗 × 𝓗` are
  `cosh d_H` is `B_𝒮`.

Combined with the already proved `Task21.cosh_shellSep`, the shell distance therefore does
determine `B_𝒮` — as a *uniqueness* statement inside the class of bilinear forms, which is
the honest content of R8.
-/

noncomputable section

namespace Task29

open Task9 Task10 Task21

/-! ## Three explicit shell points -/

/-- A shell point displaced in the first spatial direction: `(5/4)² − (3/4)² = 1`. -/
def p0 : Spin := (5 / 4, ![3 / 4, 0, 0])

/-- A shell point displaced in the second spatial direction. -/
def p1 : Spin := (5 / 4, ![0, 3 / 4, 0])

/-- A shell point displaced in the third spatial direction. -/
def p2 : Spin := (5 / 4, ![0, 0, 3 / 4])

theorem p0_mem_shell : p0 ∈ Shell := by
  rw [mem_shell_iff]
  refine ⟨by norm_num [p0], ?_⟩
  simp [p0, sip]
  norm_num

theorem p1_mem_shell : p1 ∈ Shell := by
  rw [mem_shell_iff]
  refine ⟨by norm_num [p1], ?_⟩
  simp [p1, sip]
  norm_num

theorem p2_mem_shell : p2 ∈ Shell := by
  rw [mem_shell_iff]
  refine ⟨by norm_num [p2], ?_⟩
  simp [p2, sip]
  norm_num

/-! ## The shell spans the carrier -/

/-- The three spatial unit vectors of the carrier. -/
def u0 : Spin := (0, ![1, 0, 0])
def u1 : Spin := (0, ![0, 1, 0])
def u2 : Spin := (0, ![0, 0, 1])

private theorem u0_eq : u0 = (4 / 3 : ℝ) • (p0 - (5 / 4 : ℝ) • sOne) := by
  apply Prod.ext
  · norm_num [u0, p0, sOne]
  · funext j
    fin_cases j <;> norm_num [u0, p0, sOne]

private theorem u1_eq : u1 = (4 / 3 : ℝ) • (p1 - (5 / 4 : ℝ) • sOne) := by
  apply Prod.ext
  · norm_num [u1, p1, sOne]
  · funext j
    fin_cases j <;> norm_num [u1, p1, sOne]

private theorem u2_eq : u2 = (4 / 3 : ℝ) • (p2 - (5 / 4 : ℝ) • sOne) := by
  apply Prod.ext
  · norm_num [u2, p2, sOne]
  · funext j
    fin_cases j <;> norm_num [u2, p2, sOne]

private theorem mem_span_of_shell {x : Spin} (hx : x ∈ Shell) :
    x ∈ Submodule.span ℝ Shell := Submodule.subset_span hx

theorem u0_mem_span : u0 ∈ Submodule.span ℝ Shell := by
  rw [u0_eq]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _ (mem_span_of_shell p0_mem_shell)
      (Submodule.smul_mem _ _ (mem_span_of_shell one_mem_shell)))

theorem u1_mem_span : u1 ∈ Submodule.span ℝ Shell := by
  rw [u1_eq]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _ (mem_span_of_shell p1_mem_shell)
      (Submodule.smul_mem _ _ (mem_span_of_shell one_mem_shell)))

theorem u2_mem_span : u2 ∈ Submodule.span ℝ Shell := by
  rw [u2_eq]
  exact Submodule.smul_mem _ _
    (Submodule.sub_mem _ (mem_span_of_shell p2_mem_shell)
      (Submodule.smul_mem _ _ (mem_span_of_shell one_mem_shell)))

private theorem decompose (x : Spin) :
    x = x.1 • sOne + x.2 0 • u0 + x.2 1 • u1 + x.2 2 • u2 := by
  apply Prod.ext
  · norm_num [sOne, u0, u1, u2]
  · funext j
    fin_cases j <;> simp [sOne, u0, u1, u2]

/-- **Issue C, step 1.**  The unit future shell spans the carrier. -/
theorem span_shell_eq_top : Submodule.span ℝ Shell = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  rw [decompose x]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (mem_span_of_shell one_mem_shell))
        (Submodule.smul_mem _ _ u0_mem_span))
      (Submodule.smul_mem _ _ u1_mem_span))
    (Submodule.smul_mem _ _ u2_mem_span)

/-! ## `B_𝒮` as a bilinear map, and the determination statement -/

/-- The intrinsic bilinear form packaged as a bilinear map. -/
def BSbil : Spin →ₗ[ℝ] Spin →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ BS BS_add_left (fun c x y => by rw [BS_smul_left]; rfl)
    BS_add_right (fun c x y => by rw [BS_smul_right]; rfl)

@[simp] theorem BSbil_apply (x y : Spin) : BSbil x y = BS x y := rfl

/-- **Issue C, step 2.**  Two bilinear forms that agree on the shell agree everywhere. -/
theorem bilin_eq_of_eq_on_shell (b c : Spin →ₗ[ℝ] Spin →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ Shell, ∀ y ∈ Shell, b x y = c x y) : b = c := by
  refine LinearMap.ext_on span_shell_eq_top ?_
  intro x hx
  exact LinearMap.ext_on span_shell_eq_top (fun y hy => h x hx y hy)

/-- **Issue C, main statement.**  A bilinear form whose values on the unit future shell are
`cosh` of the intrinsic shell distance is exactly `B_𝒮`.  So the metric space `(𝓗, d_H)`
determines the bilinear form of the carrier, once one asks for a *bilinear* extension.  No
scaling argument is needed — and indeed a scaling argument could not work, since positive
multiples of shell points fill only the open future cone. -/
theorem BS_determined_by_shell_distance (b : Spin →ₗ[ℝ] Spin →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ Shell, ∀ y ∈ Shell, b x y = Real.cosh (shellSep x y)) :
    b = BSbil := by
  refine bilin_eq_of_eq_on_shell b BSbil ?_
  intro x hx y hy
  rw [h x hx y hy, cosh_shellSep hx hy, BSbil_apply]

/-- Packaged endpoint of probe 2. -/
theorem task29_shell_distance_determines_BS :
    Submodule.span ℝ Shell = ⊤ ∧
      (∀ b : Spin →ₗ[ℝ] Spin →ₗ[ℝ] ℝ,
        (∀ x ∈ Shell, ∀ y ∈ Shell, b x y = Real.cosh (shellSep x y)) → b = BSbil) :=
  ⟨span_shell_eq_top, BS_determined_by_shell_distance⟩

end Task29
