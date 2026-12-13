import Kinematics.CompatibilityImports
import Kinematics.Task6Carrier
import Kinematics.DetPreserving

/-!
# Task 6, Sections 10–14 : which two-sided algebraic actions can act on the carrier

Section 10 removes the two obvious alternatives by explicit counterexamples.
Sections 11–13 characterize the two-sided actions `H ↦ A H R` that preserve the Hermitian
carrier, then the determinant, then the positive cone.
Section 14 packages the resulting **conditional** uniqueness statement.

The result is uniqueness *within the explicitly delimited class of invertible two-sided
algebraic actions*; nothing is claimed about arbitrary (nonlinear, or non-two-sided) actions.
-/

noncomputable section

open Matrix Complex Herm2 SpinLorentz
open scoped ComplexOrder

namespace Action

abbrev M2 : Type := Herm2.M2

/-! ## Section 10 : obstruction tests for the two obvious alternatives -/

/-- **Section 10.1.** Ordinary left multiplication does not preserve the Hermitian carrier. -/
theorem left_mul_not_hermitian :
    ∃ A H : M2, H.IsHermitian ∧ ¬ (A * H).IsHermitian :=
  ⟨sigma1, sigma3, sigma3_isHermitian, Herm2.mul_not_hermitian⟩

/-- The non-unitary invertible matrix `diag(2,1)`. -/
def A21 : M2 := !![2, 0; 0, 1]

/-- Its inverse. -/
def A21inv : M2 := !![1/2, 0; 0, 1]

theorem A21_mul_inv : A21 * A21inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A21, A21inv, Matrix.mul_apply, Fin.sum_univ_succ]

theorem A21inv_mul : A21inv * A21 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A21, A21inv, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Section 10.2.** Ordinary similarity conjugation does not preserve the Hermitian carrier
for a general (non-unitary) invertible matrix: `A σ₁ A⁻¹` is not Hermitian for `A = diag(2,1)`. -/
theorem similarity_not_hermitian :
    ¬ (A21 * sigma1 * A21inv).IsHermitian := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [A21, A21inv, sigma1, Matrix.mul_apply, Fin.sum_univ_succ,
    Matrix.conjTranspose_apply] at this
  norm_num at this

/-- **Section 10.3.** Similarity conjugation *does* preserve Hermiticity for unitary `A`,
because then `A⁻¹ = Aᴴ` and similarity coincides with `*`-congruence. -/
theorem similarity_hermitian_of_unitary {A : M2} (hA : A * Aᴴ = 1) {H : M2} (hH : H.IsHermitian)
    {B : M2} (hB : A * B = 1) : (A * H * B).IsHermitian := by
  have h1 : Aᴴ * A = 1 := mul_eq_one_comm.1 hA
  have hBA : B = Aᴴ := by
    calc B = (Aᴴ * A) * B := by rw [h1, Matrix.one_mul]
      _ = Aᴴ * (A * B) := by rw [Matrix.mul_assoc]
      _ = Aᴴ := by rw [hB, Matrix.mul_one]
  rw [hBA]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH,
    Matrix.mul_assoc]

/-! ## Section 11 : Hermiticity forces the right factor to be `r Aᴴ` -/

/-- Any matrix commuting with every Hermitian matrix is a complex scalar.  (Only `σ₁` and `σ₃`
are used.) -/
theorem scalar_of_commutes_hermitian {C : M2}
    (h : ∀ H : M2, H.IsHermitian → H * C = C * H) : ∃ lam : ℂ, C = lam • (1 : M2) := by
  have h3 := h sigma3 sigma3_isHermitian
  have h1 := h sigma1 sigma1_isHermitian
  have e01 : C 0 1 = 0 := by
    have := congrFun (congrFun h3 0) 1
    simp [sigma3, Matrix.mul_apply, Fin.sum_univ_succ] at this
    linear_combination this / 2
  have e10 : C 1 0 = 0 := by
    have := congrFun (congrFun h3 1) 0
    simp [sigma3, Matrix.mul_apply, Fin.sum_univ_succ] at this
    linear_combination -this / 2
  have e00 : C 1 1 = C 0 0 := by
    have := congrFun (congrFun h1 0) 1
    simp [sigma1, Matrix.mul_apply, Fin.sum_univ_succ] at this
    exact this
  refine ⟨C 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e01, e10, e00]

/-- **Section 11.** If `H ↦ A H R` preserves the Hermitian carrier, with `A, R` invertible,
then `R = r Aᴴ` for a nonzero real `r`. -/
theorem twoSided_hermitian_forces_star_rightFactor (A R : GL2C)
    (h : ∀ H : M2, H.IsHermitian → ((A : M2) * H * (R : M2)).IsHermitian) :
    ∃ r : ℝ, r ≠ 0 ∧ (R : M2) = (r : ℂ) • (A : M2)ᴴ := by
  set a : M2 := (A : M2) with ha
  set ai : M2 := ((A⁻¹ : GL2C) : M2) with hai
  have hia : ai * a = 1 := GL_coe_inv_mul A
  have hai' : a * ai = 1 := GL_coe_mul_inv A
  -- `C := R (Aᴴ)⁻¹`
  set C : M2 := (R : M2) * aiᴴ with hC
  have hRC : (R : M2) = C * aᴴ := by
    rw [hC, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hai', Matrix.conjTranspose_one,
      Matrix.mul_one]
  -- Hermiticity, rewritten
  have key : ∀ H : M2, H.IsHermitian → H * C = C ᴴ * H := by
    intro H hH
    have hherm := h H hH
    have h1 : (a * H * (R : M2))ᴴ = a * H * (R : M2) := hherm
    rw [hRC] at h1
    have h2 : (a * H * (C * aᴴ))ᴴ = a * Cᴴ * H * aᴴ := by
      simp [Matrix.conjTranspose_mul, hH.eq, Matrix.mul_assoc]
    rw [h2] at h1
    have h3 : a * (H * C) * aᴴ = a * (Cᴴ * H) * aᴴ := by
      calc a * (H * C) * aᴴ = a * H * (C * aᴴ) := by simp [Matrix.mul_assoc]
        _ = a * Cᴴ * H * aᴴ := h1.symm
        _ = a * (Cᴴ * H) * aᴴ := by simp [Matrix.mul_assoc]
    -- cancel `a` on the left and `aᴴ` on the right
    have hcancelL : ∀ M N : M2, a * M * aᴴ = a * N * aᴴ → M = N := by
      intro M N hMN
      have h4 : ai * (a * M * aᴴ) * aiᴴ = ai * (a * N * aᴴ) * aiᴴ := by rw [hMN]
      have hstar : aᴴ * aiᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hia, Matrix.conjTranspose_one]
      have hsimp : ∀ M : M2, ai * (a * M * aᴴ) * aiᴴ = M := by
        intro M
        calc ai * (a * M * aᴴ) * aiᴴ = (ai * a) * M * (aᴴ * aiᴴ) := by simp [Matrix.mul_assoc]
          _ = M := by rw [hia, hstar, Matrix.one_mul, Matrix.mul_one]
      rw [hsimp, hsimp] at h4
      exact h4
    exact hcancelL _ _ h3
  -- `C` is self-adjoint (take `H = I`) and central
  have hCself : Cᴴ = C := by
    have := key 1 Matrix.isHermitian_one
    simpa using this.symm
  have hcomm : ∀ H : M2, H.IsHermitian → H * C = C * H := by
    intro H hH
    rw [key H hH, hCself]
  obtain ⟨lam, hlam⟩ := scalar_of_commutes_hermitian hcomm
  -- self-adjointness forces `lam` real
  have hlamreal : (starRingEnd ℂ) lam = lam := by
    have := hCself
    rw [hlam] at this
    have h0 := congrFun (congrFun this 0) 0
    simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using h0
  have hlamre : lam = ((lam.re : ℝ) : ℂ) := by
    have := Complex.conj_eq_iff_re.1 hlamreal
    exact this.symm
  refine ⟨lam.re, ?_, ?_⟩
  · intro hzero
    have hlam0 : lam = 0 := by rw [hlamre, hzero]; simp
    have hC0 : C = 0 := by rw [hlam, hlam0]; simp
    have hR0 : (R : M2) = 0 := by rw [hRC, hC0]; simp
    have : (1 : M2) = 0 := by
      have := GL_coe_inv_mul R
      rw [hR0, Matrix.mul_zero] at this
      exact this.symm
    have h01 := congrFun (congrFun this 0) 0
    simp at h01
  · rw [hRC, hlam, ← hlamre]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]

/-! ## Section 12 : the residual real multiplicative character -/

/-- **Section 12.** If the family `F_A(H) = A H (r(A) Aᴴ)` satisfies the group action law, then
`r` is a real multiplicative character. -/
theorem twoSided_action_scalar_character (r : GL2C → ℝ)
    (hlaw : ∀ (A B : GL2C) (H : M2), H.IsHermitian →
      ((A * B : GL2C) : M2) * H * ((r (A * B) : ℂ) • ((A * B : GL2C) : M2)ᴴ)
        = (A : M2) * ((B : M2) * H * ((r B : ℂ) • (B : M2)ᴴ)) * ((r A : ℂ) • (A : M2)ᴴ))
    (A B : GL2C) : r (A * B) = r A * r B := by
  have h := hlaw A B 1 Matrix.isHermitian_one
  set P : M2 := (A : M2) * (B : M2) * ((B : M2)ᴴ * (A : M2)ᴴ) with hP
  have hL : ((A * B : GL2C) : M2) * 1 * ((r (A * B) : ℂ) • ((A * B : GL2C) : M2)ᴴ)
      = ((r (A * B) : ℝ) : ℂ) • P := by
    have hc : ((A * B : GL2C) : M2) = (A : M2) * (B : M2) := rfl
    rw [hP, hc, Matrix.conjTranspose_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
  have hR : (A : M2) * ((B : M2) * 1 * ((r B : ℂ) • (B : M2)ᴴ)) * ((r A : ℂ) • (A : M2)ᴴ)
      = ((r A * r B : ℝ) : ℂ) • P := by
    rw [hP]
    push_cast
    simp only [Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm ((r A : ℂ)) ((r B : ℂ))]
    congr 1
    simp [Matrix.mul_assoc]
  rw [hL, hR] at h
  -- `P` is invertible, hence nonzero
  have hA : (A : M2).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (A : M2)).1 (Units.isUnit A)).ne_zero
  have hB : (B : M2).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (B : M2)).1 (Units.isUnit B)).ne_zero
  have hPdet : P.det ≠ 0 := by
    simp only [hP, Matrix.det_mul, Matrix.det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero hA hB) (mul_ne_zero (star_ne_zero.2 hB) (star_ne_zero.2 hA))
  have hPne : P ≠ 0 := fun hc => hPdet (by rw [hc]; exact Matrix.det_zero)
  obtain ⟨i, j, hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hPne (by ext i j; simp [hc i j])
  have hentry := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hentry
  have hcast : ((r (A * B) : ℝ) : ℂ) = ((r A * r B : ℝ) : ℂ) :=
    mul_right_cancel₀ hij hentry
  exact_mod_cast hcast

/-! ## Section 13 : determinant and cone preservation fix the character -/

/-- **Section 13.1.** Determinant preservation forces `r² = 1`. -/
theorem det_preservation_forces_sign {A : GL2C} (hA : A ∈ DetPreservingCongruence) (r : ℝ)
    (hdet : ∀ H : M2, H.IsHermitian →
      ((r : ℂ) • ((A : M2) * H * (A : M2)ᴴ)).det = H.det) : r ^ 2 = 1 := by
  have h1 := hdet 1 Matrix.isHermitian_one
  have hAA : ((A : M2) * 1 * (A : M2)ᴴ).det = 1 := by
    have := hA oneHerm
    simpa using this
  rw [Matrix.det_smul, hAA, Matrix.det_one, mul_one] at h1
  simp only [Fintype.card_fin] at h1
  have h2 : ((r ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; exact h1
  exact_mod_cast h2

/-- **Section 13.2.** Positive-cone preservation excludes `r = -1`. -/
theorem psd_preservation_forces_positive_sign {A : GL2C} (r : ℝ) (hr : r ^ 2 = 1)
    (hcone : ∀ H : M2, H.PosSemidef → ((r : ℂ) • ((A : M2) * H * (A : M2)ᴴ)).PosSemidef) :
    r = 1 := by
  have hcases : r = 1 ∨ r = -1 := by
    have h0 : (r - 1) * (r + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h0 with h | h
    · left; linarith
    · right; linarith
  rcases hcases with h | h
  · exact h
  · exfalso
    subst h
    have hpd : ((A : M2) * 1 * (A : M2)ᴴ).PosDef := by
      have := Carrier.posDef_congruence (Units.isUnit A) (H := (1 : M2)) Matrix.PosDef.one
      simpa using this
    have hps := hcone 1 Matrix.PosDef.one.posSemidef
    have hneg : (((-1 : ℝ) : ℂ) • ((A : M2) * 1 * (A : M2)ᴴ)) = -((A : M2) * 1 * (A : M2)ᴴ) := by
      push_cast; module
    rw [hneg] at hps
    have hx : ((![1, 0] : Fin 2 → ℂ)) ≠ 0 := by
      intro hcc; have := congrFun hcc 0; simp at this
    have h1 := hpd.dotProduct_mulVec_pos hx
    have h2 := hps.dotProduct_mulVec_nonneg ![1, 0]
    rw [Matrix.neg_mulVec, dotProduct_neg] at h2
    exact absurd (lt_of_lt_of_le h1 (neg_nonneg.1 h2)) (lt_irrefl 0)

/-! ## Section 14 : the conditional uniqueness of `*`-congruence -/

/-- **Section 14.** *Conditional* uniqueness: within the class of invertible two-sided
algebraic actions `H ↦ A H R`, simultaneous preservation of the Hermitian carrier, of the
determinant and of the positive cone forces `R = Aᴴ`.

This is **not** uniqueness among arbitrary (nonlinear or non-two-sided) actions. -/
theorem congruence_unique_among_twoSided_det_cone_actions (A R : GL2C)
    (hA : A ∈ DetPreservingCongruence)
    (hherm : ∀ H : M2, H.IsHermitian → ((A : M2) * H * (R : M2)).IsHermitian)
    (hdet : ∀ H : M2, H.IsHermitian → ((A : M2) * H * (R : M2)).det = H.det)
    (hcone : ∀ H : M2, H.PosSemidef → ((A : M2) * H * (R : M2)).PosSemidef) :
    (R : M2) = (A : M2)ᴴ := by
  obtain ⟨r, hr0, hR⟩ := twoSided_hermitian_forces_star_rightFactor A R hherm
  have hrw : ∀ H : M2, (A : M2) * H * (R : M2) = (r : ℂ) • ((A : M2) * H * (A : M2)ᴴ) := by
    intro H
    rw [hR]
    simp
  have hr2 : r ^ 2 = 1 := by
    apply det_preservation_forces_sign hA r
    intro H hH
    rw [← hrw H]
    exact hdet H hH
  have hrpos : r = 1 := by
    apply psd_preservation_forces_positive_sign r hr2
    intro H hH
    rw [← hrw H]
    exact hcone H hH
  rw [hR, hrpos]
  simp

end Action
