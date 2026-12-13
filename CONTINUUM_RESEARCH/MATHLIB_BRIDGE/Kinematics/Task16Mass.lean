import Kinematics.CompatibilityImports
import Kinematics.Task15Spinor
import Kinematics.Task15Phase

/-!
# Task 16, Part A : hardening the mass classification

Task 15 recorded the status of a mass parameter as `NEW_INPUT_REQUIRED`, on the strength of
`Task15.dirac_mass_rescales`: a solution of `Dψ = m·ψ` is carried by the dilation
`x ↦ l • x` to a solution of `Dψ = (l·m)·ψ`.

This module audits that inference.  It proves three things.

* **The dilations used in that argument are not automorphisms of the frozen structure.**
  `dilation_jordan_iff` : `x ↦ l • x` intertwines the Jordan product only for `l = 0` or
  `l = 1`; `dilation_not_NS_preserving` : for `l² ≠ 1` it does not preserve the intrinsic
  norm, hence (`dilation_not_mem_GLorWide`) it does not lie in the frozen invariance group.
  So `dirac_mass_rescales` says *"a mass term is not invariant under a rescaling that the
  frozen data do not admit as a symmetry"*, which is strictly weaker than
  *"no scalar can be constructed from the frozen data"*.

* **A nonzero scalar invariant under the frozen automorphisms does exist.**
  `frozen_data_determine_a_nonzero_invariant_scalar` : the value `N(1) = 1` is nonzero and
  is unchanged both by every element of the intrinsic Lorentz group `G_L` and by every
  Jordan automorphism (which fixes the unit, `jordanAut_fixes_unit`).  Hence the sentence
  *"there exists no canonically determined nonzero scalar from the frozen baseline"* is
  **false** under the automorphism-invariance reading of "canonical".

* **Nothing selects a value in the mass slot.**  `mass_solution_exists` : for *every* real
  `m` the equation `Dψ = m·ψ` has a nonvanishing differentiable solution on the constructed
  Clifford module, and `mass_values_not_separated` packages the resulting non-selection.

The resulting Task-16 verdict is therefore `MASS_NONCANONICAL`, not
`MASS_NEW_INPUT_REQUIRED`; see `REPORT_TASK16_FRONTIER_HARDENING.md`.

No physical interpretation of the scalar `m` is claimed anywhere: `m` is the coefficient of
a zeroth-order term in a first-order differential operator, nothing else.
-/

noncomputable section

namespace Task16

open Task9 Task10 Task15 Matrix

/-! ## A1. The dilations of the Task-15 argument are not symmetries of the frozen data -/

/-- A Jordan automorphism of the frozen spin factor. -/
def IsJordanAut (f : Spin ≃ₗ[ℝ] Spin) : Prop := ∀ x y : Spin, f (sJ x y) = sJ (f x) (f y)

/-- A Jordan automorphism fixes the unit: the unit is characterized by the product alone. -/
theorem jordanAut_fixes_unit {f : Spin ≃ₗ[ℝ] Spin} (hf : IsJordanAut f) : f sOne = sOne := by
  have hunit : ∀ y : Spin, sJ (f sOne) y = y := by
    intro y
    have hy : f (f.symm y) = y := f.apply_symm_apply y
    have := hf sOne (f.symm y)
    rw [sJ_one_left, hy] at this
    exact this.symm
  have := hunit sOne
  rwa [sJ_one_right] at this

/-- The dilation `x ↦ l • x` scales the Jordan product by `l²`. -/
theorem sJ_dilation (l : ℝ) (x y : Spin) : sJ (l • x) (l • y) = (l ^ 2) • sJ x y := by
  rw [sJ_smul_left, sJ_comm, sJ_smul_left, sJ_comm]
  rw [smul_smul]
  ring_nf

/-- **A1.**  The dilation `x ↦ l • x` respects the Jordan product only for `l = 0, 1`.  In
particular no dilation with `l ∉ {0, 1}` is an automorphism of the frozen algebra. -/
theorem dilation_jordan_iff (l : ℝ) :
    (∀ x y : Spin, l • sJ x y = sJ (l • x) (l • y)) ↔ (l = 0 ∨ l = 1) := by
  constructor
  · intro h
    have h1 := h sOne sOne
    rw [sJ_one_left, sJ_dilation, sJ_one_left] at h1
    have h2 : l = l ^ 2 := by
      have := congrArg Prod.fst h1
      simpa [sOne] using this
    have h3 : l * (l - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> intro x y <;> rw [sJ_dilation] <;> simp

/-- The dilation with `l² ≠ 1` does not preserve the intrinsic norm. -/
theorem dilation_not_NS_preserving {l : ℝ} (hl : l ^ 2 ≠ 1) :
    ¬ (∀ x : Spin, NS (l • x) = NS x) := by
  intro h
  exact dilation_changes_norm hl (h sOne)

/-- **A1.**  Consequently, whatever linear automorphism a dilation with `l² ≠ 1` may be, it
is not a member of the frozen (wide) invariance group. -/
theorem dilation_not_mem_GLorWide {l : ℝ} (hl : l ^ 2 ≠ 1) (F : Spin ≃ₗ[ℝ] Spin)
    (hF : ∀ x : Spin, F x = l • x) : ¬ IsGLorWide F := by
  rintro ⟨h1, -⟩
  exact dilation_not_NS_preserving hl (fun x => by rw [← hF x]; exact h1 x)

/-! ## A2. A nonzero scalar *is* canonically attached to the frozen data -/

@[simp] theorem NS_sOne : NS sOne = 1 := by simp [NS_def, sOne, sip]

/-- Every element of the intrinsic Lorentz group leaves the unit's norm unchanged. -/
theorem GLor_NS_unit {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) : NS (F sOne) = 1 := by
  rw [GLor_NS hF, NS_sOne]

/-- **A2 (refutation of the strong Task-15 reading).**  The frozen baseline *does* determine
a nonzero scalar which is invariant under its automorphisms: the norm of the Jordan unit.
Hence "no canonically determined nonzero scalar exists" is false when "canonical" is read as
"invariant under the automorphisms of the frozen structure".

This does **not** say that the scalar is a mass: it is a normalization of the frozen data,
and nothing below links it to the mass slot of a differential operator. -/
theorem frozen_data_determine_a_nonzero_invariant_scalar :
    ∃ m : ℝ, m ≠ 0 ∧ (∀ F ∈ GLor, NS (F sOne) = m)
      ∧ (∀ f : Spin ≃ₗ[ℝ] Spin, IsJordanAut f → NS (f sOne) = m) :=
  ⟨1, one_ne_zero, fun _ hF => GLor_NS_unit hF,
    fun _ hf => by rw [jordanAut_fixes_unit hf, NS_sOne]⟩

/-! ## A3. Every mass value is realized: nothing selects one -/

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The exponential profile `ψ(y) = e^{m·t(y)} · v` in the frozen time coordinate. -/
def expProfile (m : ℝ) (v : S) : Spin → S := fun y => Real.exp (m * tCoord y) • v

theorem hasFDerivAt_expProfile (m : ℝ) (v : S) (x : Spin) :
    HasFDerivAt (expProfile m v)
      ((Real.exp (m * tCoord x) • (m • tCoord : Spin →L[ℝ] ℝ)).smulRight v) x := by
  have h1 : HasFDerivAt (fun y : Spin => m * tCoord y) (m • tCoord : Spin →L[ℝ] ℝ) x := by
    simpa using! ((m • tCoord : Spin →L[ℝ] ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Spin => Real.exp (m * tCoord y))
      (Real.exp (m * tCoord x) • (m • tCoord : Spin →L[ℝ] ℝ)) x :=
    (Real.hasDerivAt_exp _).comp_hasFDerivAt x h1
  exact h2.smul_const v

theorem differentiable_expProfile (m : ℝ) (v : S) : Differentiable ℝ (expProfile m v) :=
  fun x => (hasFDerivAt_expProfile m v x).differentiableAt

theorem fderiv_expProfile (m : ℝ) (v : S) (x u : Spin) :
    fderiv ℝ (expProfile m v) x u = (Real.exp (m * tCoord x) * (m * tCoord u)) • v := by
  rw [(hasFDerivAt_expProfile m v x).fderiv]
  simp [mul_comm]

@[simp] theorem tCoord_sOne : tCoord sOne = 1 := by simp [tCoord, BS_eq, sOne, sip]

@[simp] theorem tCoord_bvec (i : Fin 3) : tCoord (bvec i) = 0 := by
  simp [tCoord, BS_eq, sOne, bvec, sip]

/-- **A3.**  For every real `m` the exponential profile solves `Dψ = m·ψ`, provided the
chosen module carries a vector fixed by the Clifford action of the unit. -/
theorem diracOp_expProfile (c : CliffordAction S) {v : S} (hv : c.act sOne v = v) (m : ℝ)
    (x : Spin) : diracOp c (expProfile m v) x = m • expProfile m v x := by
  have hsum : ∑ i : Fin 3, c.act (bvec i) (fderiv ℝ (expProfile m v) x (bvec i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [fderiv_expProfile]; simp
  rw [diracOp, hsum, sub_zero, fderiv_expProfile, tCoord_sOne, mul_one, map_smul, hv]
  simp [expProfile, mul_comm, smul_smul]

/-! ### The concrete module realizes every mass value -/

/-- The all-ones half-spinor. -/
def wOne : Fin 2 → ℂ := fun _ => 1

/-- A vector of the concrete Weyl module fixed by the Clifford action of the unit. -/
def vFix : WeylS := (wOne, wOne)

theorem weyl_act_sOne_vFix : weylAction.act sOne vFix = vFix := by
  have h : (Herm2.hMat 1 0 0 0 : Herm2.M2) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Herm2.hMat]
  show (sig sOne *ᵥ (vFix.2), sigBar sOne *ᵥ (vFix.1)) = vFix
  have hs : sig sOne = 1 := by
    simpa [sig, sOne] using h
  have hsb : sigBar sOne = 1 := by
    simpa [sigBar, sOne] using h
  rw [hs, hsb, Matrix.one_mulVec, Matrix.one_mulVec]
  rfl

theorem vFix_ne_zero : vFix ≠ 0 := by
  intro h
  have := congrArg (fun p : WeylS => p.1 0) h
  simp [vFix, wOne] at this

/-- **A3 (existence for every value).**  Every real `m` — zero or not — occurs as the
coefficient of a nonvanishing solution of the Dirac-type equation on the constructed module.
No value of `m` is distinguished by solvability. -/
theorem mass_solution_exists (m : ℝ) :
    ∃ psi : Spin → WeylS, Differentiable ℝ psi ∧ (∀ x, psi x ≠ 0) ∧
      (∀ x, diracOp weylAction psi x = m • psi x) := by
  refine ⟨expProfile m vFix, differentiable_expProfile m vFix, ?_, ?_⟩
  · intro x h
    have hx : Real.exp (m * tCoord x) ≠ 0 := Real.exp_ne_zero _
    exact vFix_ne_zero ((smul_eq_zero.mp h).resolve_left hx)
  · exact fun x => diracOp_expProfile weylAction weyl_act_sOne_vFix m x

/-- **A3 (non-separation).**  Two different mass values are both realized; the frozen data
provide no criterion preferring one to the other. -/
theorem mass_values_not_separated :
    ∀ m1 m2 : ℝ, (∃ psi : Spin → WeylS, Differentiable ℝ psi ∧ (∀ x, psi x ≠ 0) ∧
        ∀ x, diracOp weylAction psi x = m1 • psi x)
      ∧ (∃ psi : Spin → WeylS, Differentiable ℝ psi ∧ (∀ x, psi x ≠ 0) ∧
        ∀ x, diracOp weylAction psi x = m2 • psi x) :=
  fun m1 m2 => ⟨mass_solution_exists m1, mass_solution_exists m2⟩

/-! ## A4. The Task-16 mass statement -/

/-- **Task 16, Part A.**  The exact content of the hardened mass classification:

1. the frozen baseline determines a nonzero automorphism-invariant scalar (so mass is *not*
   shown to be non-constructible: the strong non-derivability reading is refuted);
2. the dilations on which the Task-15 argument rests are not automorphisms of the frozen
   algebra;
3. every real value occurs in the mass slot of a nonvanishing solution, so the covariance
   requirement selects none.

Together: the mass parameter is **noncanonical**, not *provably new input*. -/
theorem task16_mass_statement :
    (∃ m : ℝ, m ≠ 0 ∧ (∀ F ∈ GLor, NS (F sOne) = m)
        ∧ (∀ f : Spin ≃ₗ[ℝ] Spin, IsJordanAut f → NS (f sOne) = m))
    ∧ (∀ l : ℝ, (∀ x y : Spin, l • sJ x y = sJ (l • x) (l • y)) → l = 0 ∨ l = 1)
    ∧ (∀ m : ℝ, ∃ psi : Spin → WeylS, Differentiable ℝ psi ∧ (∀ x, psi x ≠ 0) ∧
        ∀ x, diracOp weylAction psi x = m • psi x) :=
  ⟨frozen_data_determine_a_nonzero_invariant_scalar,
    fun l => (dilation_jordan_iff l).mp, mass_solution_exists⟩

end Task16
