import Kinematics.CompatibilityImports
import Kinematics.Task11SpinSurj

/-!
# Task 11, Phase V (V5) : the spin group is isomorphic to `SL(2,ℂ)`

This module closes the last obligation of Phase V, which earlier phases recorded as
`NOT_YET_FORMALIZED`: the identification

  `Spin⁺ := { g ∈ Cl₃(ℝ) | g · cconj g = cconj g · g = 1 }  ≅  SL(2,ℂ)`

as *groups*, together with the statement that this same group is a two-to-one cover of the
intrinsic Lorentz group `G_L` of the carrier `𝒮`.

The proof is necessarily **model-assisted**: the target `SL(2,ℂ)` is a matrix group, so the
Task-9 faithful representation `Task9.rho : Cl₃(ℝ) →ₐ[ℝ] M₂(ℂ)` (an isomorphism,
`Task9.cliffordEquivM2`) is used.  This is a *representation* of the intrinsic algebra, not a
comparison with an externally postulated structure; but it is recorded here explicitly, and
the module is not submitted to the module-level intrinsic dependency audit.

Main steps.

* `Task11.rho_cconj` — under `rho`, Clifford conjugation becomes the 2×2 adjugate:
  `rho (cconj g) = trace (rho g) • 1 - rho g`;
* `Task11.mul_cconj_matrix` / `Task11.cconj_mul_matrix` — the 2×2 Cayley–Hamilton identity
  `M · (tr M • 1 - M) = det M • 1` (and on the other side);
* **`Task11.isSpinElem_iff_det`** — `IsSpinElem g ↔ det (rho g) = 1`;
* `Task11.SpinGrp` — the spin group, as a subgroup of the units of `Cl₃(ℝ)`;
* **`Task11.spinEquivSL2 : SpinGrp ≃* SL(2,ℂ)`** — the V5 isomorphism;
* `Task11.spinCover : SpinGrp →* GLor`, `Task11.spinCover_surjective`,
  `Task11.spinCover_kernel` — the induced action is onto `G_L` with kernel exactly `{±1}`;
* **`Task11.task11_V5`** — the bundled statement.

Nothing physical is claimed: `SL(2,ℂ)` here is the group of complex 2×2 matrices of
determinant one, and `G_L` is the intrinsic Lorentz group of the carrier.
-/

noncomputable section

open CliffordAlgebra Complex Herm2

namespace Task11

open Task9 Task10

/-! ## Clifford conjugation in the Pauli model -/

theorem cconj_add (x y : Cl3) : cconj (x + y) = cconj x + cconj y := by
  simp [cconj]

theorem cconj_smul (a : ℝ) (x : Cl3) : cconj (a • x) = a • cconj x := by
  simp [cconj]

theorem cconj_cle (i : Fin 3) : cconj (cle i) = - cle i := by
  simp [cconj, cle]

theorem cconj_omega : cconj omega = omega := by
  rw [omega, cconj_mul, cconj_mul, cconj_cle, cconj_cle, cconj_cle]
  simp only [mul_assoc, s20, t10, t21, mul_neg, neg_neg, neg_mul]

theorem cconj_cle_pair {i j : Fin 3} (h : i ≠ j) : cconj (cle i * cle j) = -(cle i * cle j) := by
  rw [cconj_mul, cconj_cle, cconj_cle]
  simp only [neg_mul, mul_neg, neg_neg]
  rw [cle_anticomm h, neg_neg]

/-- Clifford conjugation in monomial coordinates: it fixes the grade-0 and grade-3 parts and
negates the grade-1 and grade-2 parts. -/
theorem cconj_monoComb (c : Fin 8 → ℝ) :
    cconj (monoComb c) = monoComb ![c 0, -c 1, -c 2, -c 3, -c 4, -c 5, -c 6, c 7] := by
  rw [monoComb_expand, monoComb_expand]
  simp only [cconj_add, cconj_smul, cconj_one, cconj_cle, cconj_omega,
    cconj_cle_pair (i := 0) (j := 1) (by decide),
    cconj_cle_pair (i := 0) (j := 2) (by decide),
    cconj_cle_pair (i := 1) (j := 2) (by decide),
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [smul_neg, neg_smul]

/-- Under the Pauli representation, Clifford conjugation is the 2×2 adjugate. -/
theorem rho_cconj (g : Cl3) : rho (cconj g) = (Matrix.trace (rho g)) • (1 : M2) - rho g := by
  obtain ⟨c, rfl⟩ := exists_monoComb g
  rw [cconj_monoComb, rho_monoComb, rho_monoComb]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Complex.ext_iff] <;> try ring
  all_goals exact ⟨trivial, trivial⟩

/-! ## The 2×2 Cayley–Hamilton identity -/

theorem mul_cconj_matrix (M : M2) : M * (Matrix.trace M • (1 : M2) - M) = M.det • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.one_apply] <;> ring

theorem cconj_mul_matrix (M : M2) : (Matrix.trace M • (1 : M2) - M) * M = M.det • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.one_apply] <;> ring

/-- **V5, key step.**  The intrinsic spin condition is exactly unit determinant in the Pauli
model. -/
theorem isSpinElem_iff_det (g : Cl3) : IsSpinElem g ↔ (rho g).det = 1 := by
  constructor
  · rintro ⟨h1, -⟩
    have hr := congrArg rho h1
    rw [map_mul, rho_cconj, mul_cconj_matrix, map_one] at hr
    have h00 := congrArg (fun M : M2 => M 0 0) hr
    simpa [Matrix.one_apply] using h00
  · intro hdet
    refine ⟨?_, ?_⟩
    · exact rho_injective (by rw [map_mul, rho_cconj, mul_cconj_matrix, hdet, map_one, one_smul])
    · exact rho_injective (by rw [map_mul, rho_cconj, cconj_mul_matrix, hdet, map_one, one_smul])

/-! ## The spin group -/

/-- The spin group `Spin⁺`, as a subgroup of the units of `Cl₃(ℝ)`: the elements satisfying
the intrinsic condition `g · cconj g = cconj g · g = 1`. -/
def SpinGrp : Subgroup Cl3ˣ where
  carrier := {u | IsSpinElem (u : Cl3)}
  mul_mem' ha hb := isSpinElem_mul ha hb
  one_mem' := isSpinElem_one
  inv_mem' := by
    intro u hu
    have hinv : ((u⁻¹ : Cl3ˣ) : Cl3) = cconj (u : Cl3) :=
      Units.inv_eq_of_mul_eq_one_right hu.1
    rw [Set.mem_ofPred_eq, hinv]
    exact isSpinElem_cconj hu

theorem mem_SpinGrp {u : Cl3ˣ} : u ∈ SpinGrp ↔ IsSpinElem (u : Cl3) := Iff.rfl

/-- The unit of `Cl₃(ℝ)` attached to a spin element, with inverse its Clifford conjugate. -/
def spinUnit {g : Cl3} (hg : IsSpinElem g) : Cl3ˣ := ⟨g, cconj g, hg.1, hg.2⟩

@[simp] theorem spinUnit_coe {g : Cl3} (hg : IsSpinElem g) : ((spinUnit hg : Cl3ˣ) : Cl3) = g :=
  rfl

theorem spinUnit_mem {g : Cl3} (hg : IsSpinElem g) : spinUnit hg ∈ SpinGrp := hg

/-! ## V5: `Spin⁺ ≅ SL(2,ℂ)` -/

/-- The Pauli representation, restricted to the spin group, lands in `SL(2,ℂ)`. -/
def spinToSL2 : SpinGrp →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun u := ⟨rho ((u : Cl3ˣ) : Cl3), (isSpinElem_iff_det _).1 u.2⟩
  map_one' := by ext i j; simp
  map_mul' a b := by
    apply Subtype.ext
    change rho (((a * b : SpinGrp) : Cl3ˣ) : Cl3) =
      rho ((a : Cl3ˣ) : Cl3) * rho ((b : Cl3ˣ) : Cl3)
    rw [Subgroup.coe_mul, Units.val_mul, map_mul]

@[simp] theorem spinToSL2_coe (u : SpinGrp) :
    ((spinToSL2 u : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      = rho ((u : Cl3ˣ) : Cl3) := rfl

theorem spinToSL2_injective : Function.Injective spinToSL2 := by
  intro u v h
  have hr : rho ((u : Cl3ˣ) : Cl3) = rho ((v : Cl3ˣ) : Cl3) := congrArg Subtype.val h
  exact Subtype.ext (Units.ext (rho_injective hr))

theorem spinToSL2_surjective : Function.Surjective spinToSL2 := by
  intro A
  set g : Cl3 := cliffordEquivM2.symm (A : Matrix (Fin 2) (Fin 2) ℂ) with hgdef
  have hrho : rho g = (A : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hgdef, ← cliffordEquivM2_apply, AlgEquiv.apply_symm_apply]
  have hg : IsSpinElem g := (isSpinElem_iff_det g).2 (by rw [hrho]; exact A.2)
  refine ⟨⟨spinUnit hg, spinUnit_mem hg⟩, ?_⟩
  exact Subtype.ext hrho

/-- **V5.**  The intrinsic spin group of `Cl₃(ℝ)` is isomorphic, as a group, to `SL(2,ℂ)`. -/
def spinEquivSL2 : SpinGrp ≃* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  MulEquiv.ofBijective spinToSL2 ⟨spinToSL2_injective, spinToSL2_surjective⟩

@[simp] theorem spinEquivSL2_coe (u : SpinGrp) :
    ((spinEquivSL2 u : Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      = rho ((u : Cl3ˣ) : Cl3) := rfl

/-! ## The covering homomorphism onto the intrinsic Lorentz group -/

/-- The induced action of the spin group on the carrier, as a group homomorphism onto the
intrinsic Lorentz group `G_L`. -/
def spinCover : SpinGrp →* GLor where
  toFun u := ⟨spinLorEquiv u.2, spinLorEquiv_mem_GLor u.2⟩
  map_one' := by
    refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    show spinLor ((1 : Cl3ˣ) : Cl3) x = _
    rw [Units.val_one, spinLor_one]
    simp
  map_mul' a b := by
    refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    show spinLor (((a * b : SpinGrp) : Cl3ˣ) : Cl3) x = _
    rw [Subgroup.coe_mul, Units.val_mul,
      spinLor_mul ((a : Cl3ˣ) : Cl3) ((b : Cl3ˣ) : Cl3) x]
    rfl

@[simp] theorem spinCover_apply (u : SpinGrp) (x : Spin) :
    ((spinCover u : GLor) : Spin ≃ₗ[ℝ] Spin) x = spinLor ((u : Cl3ˣ) : Cl3) x := rfl

theorem spinCover_surjective : Function.Surjective spinCover := by
  intro F
  obtain ⟨g, hg, hF⟩ := spinLor_surjective_onto_GLor F.2
  refine ⟨⟨spinUnit hg, spinUnit_mem hg⟩, ?_⟩
  exact Subtype.ext (by simpa [spinCover] using hF)

/-- The kernel of the covering homomorphism is exactly `{±1}`. -/
theorem spinCover_kernel (u : SpinGrp) :
    spinCover u = 1 ↔ ((u : Cl3ˣ) : Cl3) = 1 ∨ ((u : Cl3ˣ) : Cl3) = -1 := by
  rw [← kernel_exactly_pm_one u.2]
  constructor
  · intro h x
    have := congrArg (fun F : GLor => (F : Spin ≃ₗ[ℝ] Spin) x) h
    simpa using this
  · intro h
    refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    simpa using h x

/-! ## The bundled Phase-V (V5) statement -/

/-- **Task 11, Phase V, obligation V5 (bundled).**

The intrinsic spin group `Spin⁺ = {g ∈ Cl₃(ℝ) : g cconj g = cconj g g = 1}` is isomorphic to
`SL(2,ℂ)`, and its induced action on the carrier `𝒮` is a surjection onto the intrinsic
Lorentz group `G_L` whose kernel is exactly `{±1}`. -/
theorem task11_V5 :
    Nonempty (SpinGrp ≃* Matrix.SpecialLinearGroup (Fin 2) ℂ) ∧
    Function.Surjective spinCover ∧
    (∀ u : SpinGrp, spinCover u = 1 ↔ ((u : Cl3ˣ) : Cl3) = 1 ∨ ((u : Cl3ˣ) : Cl3) = -1) :=
  ⟨⟨spinEquivSL2⟩, spinCover_surjective, spinCover_kernel⟩

end Task11
