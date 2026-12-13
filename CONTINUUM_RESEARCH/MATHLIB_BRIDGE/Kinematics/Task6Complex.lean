import Kinematics.CompatibilityImports
import Kinematics.Herm2
import Kinematics.Task6Actions

/-!
# Task 6, Sections 29–30 : the role of the complex scalars, and the centre

* Section 29 compares the real symmetric `2 × 2` carrier (real dimension `3`, determinant of
  signature `(1,2)`) with the complex Hermitian carrier (real dimension `4`, determinant of
  signature `(1,3)`).
* Section 30 identifies the centre of `M₂(ℂ)` with the complex scalars, and shows that the
  central square roots of `-I` are exactly `± i I`.

**Proof boundary.**  Section 29 proves the role of the complex scalars *within the `2 × 2`
self-adjoint matrix mechanism*.  It does not prove that ℂ is the unique possible mathematical
origin of a `(1,3)` form.  Section 30 is a rigidity statement inside the already chosen real
matrix algebra; it does not derive the complex field.
-/

noncomputable section

open Matrix Complex Herm2

namespace Carrier

/-! ## Section 29 : the real symmetric carrier `Sym₂(ℝ)` -/

/-- `S(T, X, Z) = !![T + Z, X; X, T - Z]`. -/
def symMat (T X Z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![T + Z, X; X, T - Z]

theorem symMat_isSymm (T X Z : ℝ) : (symMat T X Z)ᵀ = symMat T X Z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symMat, Matrix.transpose_apply]

/-- The real symmetric `2 × 2` matrices, as a real subspace. -/
def Sym2 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  carrier := {S | Sᵀ = S}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.transpose_add, ha, hb]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.transpose_smul, ha]

theorem mem_Sym2 {S : Matrix (Fin 2) (Fin 2) ℝ} : S ∈ Sym2 ↔ Sᵀ = S := Iff.rfl

/-- Coordinates `(T, X, Z)` for the real symmetric carrier. -/
def symCoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Sym2 where
  toFun v := ⟨symMat (v 0) (v 1) (v 2), symMat_isSymm _ _ _⟩
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symMat] <;> ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symMat] <;> ring
  invFun S := ![((S : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (S : Matrix (Fin 2) (Fin 2) ℝ) 1 1) / 2,
    (S : Matrix (Fin 2) (Fin 2) ℝ) 0 1,
    ((S : Matrix (Fin 2) (Fin 2) ℝ) 0 0 - (S : Matrix (Fin 2) (Fin 2) ℝ) 1 1) / 2]
  left_inv v := by
    funext i
    fin_cases i <;> simp [symMat]
  right_inv S := by
    obtain ⟨S, hS⟩ := S
    have h10 : S 1 0 = S 0 1 := by
      have := congrFun (congrFun hS 0) 1
      simpa [Matrix.transpose_apply] using this
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symMat, h10] <;> ring

/-- **Section 29.** `Sym₂(ℝ)` has real dimension `3`. -/
theorem finrank_Sym2 : Module.finrank ℝ Sym2 = 3 := by
  rw [← LinearEquiv.finrank_eq symCoordEquiv]
  simp

/-- **Section 29.** The determinant on `Sym₂(ℝ)` is the `(1,2)` form `T² - X² - Z²`. -/
theorem realSym2_det_signature (T X Z : ℝ) :
    (symMat T X Z).det = T ^ 2 - X ^ 2 - Z ^ 2 := by
  rw [symMat, Matrix.det_fin_two_of]; ring

/-- **Section 29.** `Herm₂(ℂ)` has real dimension `4`. -/
theorem finrank_Herm : Module.finrank ℝ Herm2.Herm = 4 := by
  rw [Module.finrank_eq_card_basis Herm2.pauliBasis]
  simp

/-- **Section 29.** The determinant on `Herm₂(ℂ)` is the `(1,3)` form `T² - X² - Y² - Z²`.
The extra real coordinate `Y` is precisely the imaginary part of the off-diagonal entry. -/
theorem complexHerm2_det_signature (T X Y Z : ℝ) :
    (Herm2.hMat T X Y Z).det = ((T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2 : ℝ) : ℂ) :=
  Herm2.det_hMat T X Y Z

/-- **Section 29.** Setting the extra coordinate `Y = 0` recovers the real symmetric carrier:
`H(T, X, 0, Z)` is the entrywise-real matrix `S(T, X, Z)`. -/
theorem hMat_Y_zero_eq_symMat (T X Z : ℝ) (i j : Fin 2) :
    Herm2.hMat T X 0 Z i j = ((symMat T X Z i j : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;> norm_num [Herm2.hMat, symMat, Complex.ext_iff]

/-! ## Section 30 : the centre of `M₂(ℂ)` -/

/-- **Section 30.** An element of `M₂(ℂ)` commuting with the four standard matrix units is a
complex scalar. -/
theorem scalar_of_commutes_matrixUnits {C : M2}
    (hPP : PP * C = C * PP) (hE12 : E12 * C = C * E12) :
    ∃ lam : ℂ, C = lam • (1 : M2) := by
  have e01 : C 0 1 = 0 := by
    have h := congrFun (congrFun hPP 0) 1
    simpa [PP, Matrix.mul_apply, Fin.sum_univ_succ] using h
  have e10 : C 1 0 = 0 := by
    have h := congrFun (congrFun hPP 1) 0
    have h' : (0 : ℂ) = C 1 0 := by simpa [PP, Matrix.mul_apply, Fin.sum_univ_succ] using h
    exact h'.symm
  have ediag : C 0 0 = C 1 1 := by
    have h := congrFun (congrFun hE12 0) 1
    have h' : C 1 1 = C 0 0 := by simpa [E12, Matrix.mul_apply, Fin.sum_univ_succ] using h
    exact h'.symm
  refine ⟨C 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e01, e10, ediag]

/-- **Section 30.** The centre of `M₂(ℂ)` is exactly the set of complex scalar matrices. -/
theorem center_eq_complexScalars (C : M2) :
    (∀ X : M2, C * X = X * C) ↔ ∃ lam : ℂ, C = lam • (1 : M2) := by
  constructor
  · intro h
    exact scalar_of_commutes_matrixUnits (h PP).symm (h E12).symm
  · rintro ⟨lam, rfl⟩ X
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

/-- **Section 30.** The central square roots of `-I` are exactly `± i I`. -/
theorem central_sq_eq_neg_one (J : M2) (hcent : ∀ X : M2, J * X = X * J) :
    J * J = -1 ↔ J = Complex.I • (1 : M2) ∨ J = (-Complex.I) • (1 : M2) := by
  constructor
  · intro hJ
    obtain ⟨lam, rfl⟩ := (center_eq_complexScalars J).1 hcent
    have hlam : lam ^ 2 = -1 := by
      have h := congrFun (congrFun hJ 0) 0
      simp [Matrix.mul_apply, Matrix.one_apply] at h
      rw [sq]
      exact h
    have : (lam - Complex.I) * (lam + Complex.I) = 0 := by
      have : lam ^ 2 - Complex.I ^ 2 = 0 := by
        rw [hlam, Complex.I_sq]; ring
      linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · left; rw [sub_eq_zero] at h; rw [h]
    · right; rw [add_eq_zero_iff_eq_neg] at h; rw [h]
  · rintro (rfl | rfl) <;>
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul] <;>
      simp [Complex.I_mul_I]

/-- **Section 30.** The central complex structure is anti-self-adjoint: `(iI)† = -iI`. -/
theorem star_I_smul_one : (Complex.I • (1 : M2))ᴴ = (-Complex.I) • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply]

end Carrier
