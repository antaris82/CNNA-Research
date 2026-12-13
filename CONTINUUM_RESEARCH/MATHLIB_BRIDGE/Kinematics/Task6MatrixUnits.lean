import Kinematics.CompatibilityImports
import Kinematics.Herm2

/-!
# Task 6, Sections 19–28 and 31 : abstract matrix-unit reconstruction of `M₂(ℂ)`

We start from an abstract unital associative complex `*`-algebra `B` containing

* two complementary nonzero self-adjoint idempotents `p, q`;
* one normalized cross-sector element `e` with `e e† = p`, `e† e = q` and the stated supports.

From these data alone we derive the full `2 × 2` matrix-unit multiplication table, linear
independence of `p, e, e†, q` over `ℂ`, an injective star-algebra homomorphism
`Φ : M₂(ℂ) → B`, and hence a `*`-isomorphism onto the generated subalgebra.  Under an explicit
generation hypothesis, `B ≅ M₂(ℂ)`.

**Classification.**  This is an *equivalent reconstruction* of the carrier, not an assumption
reduction: Section 24 proves the converse witness inside `M₂(ℂ)`, so the two presentations
carry exactly the same information up to `*`-algebra equivalence.
-/

noncomputable section

open Matrix Complex

namespace MatrixUnits

/-! ## Section 19 : the abstract data -/

/-- Abstract matrix-unit data in a unital complex `*`-algebra `B`: two complementary nonzero
self-adjoint idempotent sectors `p, q` and one normalized cross-sector `e`. -/
structure Data (B : Type*) [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] where
  /-- first sector idempotent -/
  p : B
  /-- second sector idempotent -/
  q : B
  /-- normalized cross-sector element -/
  e : B
  star_p : star p = p
  star_q : star q = q
  p_idem : p * p = p
  q_idem : q * q = q
  p_mul_q : p * q = 0
  q_mul_p : q * p = 0
  p_add_q : p + q = 1
  p_ne_zero : p ≠ 0
  q_ne_zero : q ≠ 0
  p_mul_e : p * e = e
  e_mul_q : e * q = e
  q_mul_e : q * e = 0
  e_mul_p : e * p = 0
  e_mul_f : e * star e = p
  f_mul_e : star e * e = q

theorem eq_zero_of_smul_eq_zero {B : Type*} [Ring B] [Algebra ℂ B] {a : ℂ} {x : B}
    (h : a • x = 0) (hx : x ≠ 0) : a = 0 := by
  by_contra ha
  apply hx
  have hx' : a⁻¹ • (a • x) = x := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [← hx', h, smul_zero]

namespace Data

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B] (d : Data B)

/-- The adjoint cross-sector `f := e†`. -/
def f : B := star d.e

@[simp] theorem star_e_eq : star d.e = d.f := rfl
@[simp] theorem star_f_eq : star d.f = d.e := star_star d.e

/-! ### Derived adjoint support relations -/

theorem f_mul_p : d.f * d.p = d.f := by
  have h := congrArg star d.p_mul_e
  rw [StarMul.star_mul, d.star_p] at h
  exact h

theorem q_mul_f : d.q * d.f = d.f := by
  have h := congrArg star d.e_mul_q
  rw [StarMul.star_mul, d.star_q] at h
  exact h

theorem f_mul_q : d.f * d.q = 0 := by
  have h := congrArg star d.q_mul_e
  rw [StarMul.star_mul, d.star_q, star_zero] at h
  exact h

theorem p_mul_f : d.p * d.f = 0 := by
  have h := congrArg star d.e_mul_p
  rw [StarMul.star_mul, d.star_p, star_zero] at h
  exact h

theorem e_mul_e : d.e * d.e = 0 := by
  have h : d.e * d.e = d.e * (d.q * d.e) := by rw [← mul_assoc, d.e_mul_q]
  rw [h, d.q_mul_e, mul_zero]

theorem f_mul_f : d.f * d.f = 0 := by
  have h := congrArg star d.e_mul_e
  rw [StarMul.star_mul, star_zero] at h
  exact h

theorem e_mul_f' : d.e * d.f = d.p := d.e_mul_f
theorem f_mul_e' : d.f * d.e = d.q := d.f_mul_e

theorem e_ne_zero : d.e ≠ 0 := by
  intro h
  exact d.p_ne_zero (by rw [← d.e_mul_f', h, zero_mul])

theorem f_ne_zero : d.f ≠ 0 := by
  intro h
  exact d.q_ne_zero (by rw [← d.f_mul_e', h, zero_mul])

/-! ## Section 20 : the complete matrix-unit multiplication table -/

/-- The matrix units `E i j` built from the abstract data. -/
def E : Fin 2 → Fin 2 → B
  | 0, 0 => d.p
  | 0, 1 => d.e
  | 1, 0 => d.f
  | 1, 1 => d.q

@[simp] theorem E_00 : d.E 0 0 = d.p := rfl
@[simp] theorem E_01 : d.E 0 1 = d.e := rfl
@[simp] theorem E_10 : d.E 1 0 = d.f := rfl
@[simp] theorem E_11 : d.E 1 1 = d.q := rfl

/-- **Section 20.** The matrix-unit multiplication table `Eᵢⱼ Eₖₗ = δⱼₖ Eᵢₗ`. -/
theorem matrixUnit_relations (i j k l : Fin 2) :
    d.E i j * d.E k l = if j = k then d.E i l else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [E, reduceIte] <;>
    simp [d.p_idem, d.q_idem, d.p_mul_q, d.q_mul_p, d.p_mul_e, d.e_mul_q, d.q_mul_e,
      d.e_mul_p, d.e_mul_f', d.f_mul_e', d.f_mul_p, d.q_mul_f, d.f_mul_q, d.p_mul_f,
      d.e_mul_e, d.f_mul_f]

/-- **Section 20.** `Eᵢⱼ† = Eⱼᵢ`. -/
theorem star_E (i j : Fin 2) : star (d.E i j) = d.E j i := by
  match i, j with
  | 0, 0 => exact d.star_p
  | 0, 1 => rfl
  | 1, 0 => exact star_star d.e
  | 1, 1 => exact d.star_q

/-! ## Section 21 : linear independence -/

/-- **Section 21.** `p, e, f, q` are linearly independent over `ℂ`. -/
theorem coeffs_eq_zero {a b c z : ℂ}
    (h : a • d.p + b • d.e + c • d.f + z • d.q = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ z = 0 := by
  have hp : d.p * (a • d.p + b • d.e + c • d.f + z • d.q) * d.p = a • d.p := by
    simp [mul_add, add_mul, d.p_idem, d.p_mul_e, d.e_mul_p,
      d.p_mul_f, d.p_mul_q]
  have hq : d.q * (a • d.p + b • d.e + c • d.f + z • d.q) * d.q = z • d.q := by
    simp [mul_add, add_mul, d.q_idem, d.q_mul_e, d.q_mul_p, d.q_mul_f, d.f_mul_q]
  have hpq : d.p * (a • d.p + b • d.e + c • d.f + z • d.q) * d.q = b • d.e := by
    simp [mul_add, add_mul, d.p_idem, d.p_mul_e, d.e_mul_q, d.p_mul_f, d.p_mul_q]
  have hqp : d.q * (a • d.p + b • d.e + c • d.f + z • d.q) * d.p = c • d.f := by
    simp [mul_add, add_mul, d.q_idem, d.q_mul_e, d.q_mul_p, d.q_mul_f, d.f_mul_p]
  rw [h] at hp hq hpq hqp
  simp only [mul_zero, zero_mul] at hp hq hpq hqp
  exact ⟨MatrixUnits.eq_zero_of_smul_eq_zero hp.symm d.p_ne_zero, MatrixUnits.eq_zero_of_smul_eq_zero hpq.symm d.e_ne_zero,
    MatrixUnits.eq_zero_of_smul_eq_zero hqp.symm d.f_ne_zero, MatrixUnits.eq_zero_of_smul_eq_zero hq.symm d.q_ne_zero⟩

theorem linearIndependent : LinearIndependent ℂ ![d.p, d.e, d.f, d.q] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • d.p + g 1 • d.e + g 2 • d.f + g 3 • d.q = 0 := by
    rw [← hg]; simp [Fin.sum_univ_four]
  obtain ⟨h0, h1, h2, h3⟩ := d.coeffs_eq_zero hg'
  intro i
  fin_cases i <;> assumption

/-- Coefficient extraction: the representation in the matrix-unit basis is unique. -/
theorem coeffs_unique {a b c z a' b' c' z' : ℂ}
    (h : a • d.p + b • d.e + c • d.f + z • d.q = a' • d.p + b' • d.e + c' • d.f + z' • d.q) :
    a = a' ∧ b = b' ∧ c = c' ∧ z = z' := by
  have h0 : (a - a') • d.p + (b - b') • d.e + (c - c') • d.f + (z - z') • d.q = 0 := by
    simp only [sub_smul]
    rw [← sub_eq_zero] at h
    rw [← h]
    abel
  obtain ⟨h1, h2, h3, h4⟩ := d.coeffs_eq_zero h0
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3,
    by linear_combination h4⟩

/-! ## Section 22 : the matrix-algebra homomorphism -/

/-- **Section 22.** `Φ : M₂(ℂ) → B`, `!![a,b;c,d] ↦ a p + b e + c f + d q`. -/
def toBAlgHom : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] B where
  toFun X := X 0 0 • d.p + X 0 1 • d.e + X 1 0 • d.f + X 1 1 • d.q
  map_one' := by
    rw [show ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = 1 from Matrix.one_apply_eq 0,
      show ((1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 1 from Matrix.one_apply_eq 1,
      show ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 0 from Matrix.one_apply_ne (by decide),
      show ((1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 from Matrix.one_apply_ne (by decide),
      zero_smul, zero_smul, add_zero, add_zero, one_smul, one_smul, d.p_add_q]
  map_mul' X Y := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [add_smul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_smul,
      smul_add, d.p_idem, d.q_idem, d.p_mul_q, d.q_mul_p, d.p_mul_e, d.e_mul_q, d.q_mul_e,
      d.e_mul_p, d.e_mul_f', d.f_mul_e', d.f_mul_p, d.q_mul_f, d.f_mul_q, d.p_mul_f,
      d.e_mul_e, d.f_mul_f, smul_zero, add_zero, zero_add]
    module
  map_zero' := by simp
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul]
    abel
  commutes' r := by
    rw [show ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) r) 0 0) = r by simp [Matrix.algebraMap_eq_diagonal],
      show ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) r) 1 1) = r by simp [Matrix.algebraMap_eq_diagonal],
      show ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) r) 0 1) = 0 by
        simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne],
      show ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) r) 1 0) = 0 by
        simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne],
      zero_smul, zero_smul, add_zero, add_zero, ← smul_add, d.p_add_q,
      Algebra.algebraMap_eq_smul_one]

@[simp] theorem toBAlgHom_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    d.toBAlgHom X = X 0 0 • d.p + X 0 1 • d.e + X 1 0 • d.f + X 1 1 • d.q := rfl

/-- **Section 22.** `Φ` intertwines conjugate transpose and the `*`-operation. -/
theorem toBAlgHom_star (X : Matrix (Fin 2) (Fin 2) ℂ) :
    d.toBAlgHom Xᴴ = star (d.toBAlgHom X) := by
  simp only [toBAlgHom_apply, Matrix.conjTranspose_apply, star_add, star_smul, d.star_p,
    d.star_q, star_e_eq, star_f_eq, RCLike.star_def]
  abel

/-- **Section 22.** `Φ` as a `*`-algebra homomorphism. -/
def toBStarAlgHom : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] B where
  toFun := d.toBAlgHom
  map_one' := d.toBAlgHom.map_one
  map_mul' := d.toBAlgHom.map_mul
  map_zero' := d.toBAlgHom.map_zero
  map_add' := d.toBAlgHom.map_add
  commutes' := d.toBAlgHom.commutes
  map_star' X := d.toBAlgHom_star X

@[simp] theorem toBStarAlgHom_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    d.toBStarAlgHom X = d.toBAlgHom X := rfl

/-- **Section 22.** `Φ` is injective. -/
theorem toBAlgHom_injective : Function.Injective d.toBAlgHom := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  rw [toBAlgHom_apply] at hX
  obtain ⟨h1, h2, h3, h4⟩ := d.coeffs_eq_zero hX
  ext i j
  fin_cases i <;> fin_cases j <;> simpa using by assumption

theorem E_mem_range (i j : Fin 2) : d.E i j ∈ d.toBAlgHom.range := by
  refine ⟨Matrix.single i j 1, ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp [toBAlgHom_apply, Matrix.single_apply_same, Matrix.single_apply_of_ne]

/-! ## Section 23 : the generated subalgebra -/

/-- The range of `Φ` is the subalgebra generated by the matrix units. -/
theorem range_eq_adjoin :
    d.toBAlgHom.range = Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    have hp : d.p ∈ Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) :=
      Algebra.subset_adjoin (by simp)
    have he : d.e ∈ Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) :=
      Algebra.subset_adjoin (by simp)
    have hf : d.f ∈ Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) :=
      Algebra.subset_adjoin (by simp)
    have hq : d.q ∈ Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) :=
      Algebra.subset_adjoin (by simp)
    exact add_mem (add_mem (add_mem (Subalgebra.smul_mem _ hp _) (Subalgebra.smul_mem _ he _))
      (Subalgebra.smul_mem _ hf _)) (Subalgebra.smul_mem _ hq _)
  · rw [Algebra.adjoin_le_iff]
    rintro x (rfl | rfl | rfl | rfl)
    · exact d.E_mem_range 0 0
    · exact d.E_mem_range 0 1
    · exact d.E_mem_range 1 0
    · exact d.E_mem_range 1 1

/-- **Section 23.** The subalgebra generated by the abstract matrix units is isomorphic, as a
complex algebra, to `M₂(ℂ)`. -/
def generatedSubalg_algEquiv_matrix :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) :=
  (AlgEquiv.ofInjective d.toBAlgHom d.toBAlgHom_injective).trans
    (Subalgebra.equivOfEq _ _ d.range_eq_adjoin)

@[simp] theorem generatedSubalg_algEquiv_matrix_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((d.generatedSubalg_algEquiv_matrix X : Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B)) : B)
      = d.toBAlgHom X := rfl

/-- The equivalence onto the generated subalgebra intertwines `†` and `*`. -/
theorem generatedSubalg_algEquiv_matrix_star (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ((d.generatedSubalg_algEquiv_matrix Xᴴ : Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B)) : B)
      = star ((d.generatedSubalg_algEquiv_matrix X :
        Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B)) : B) :=
  d.toBAlgHom_star X

/-- **Section 23.** If the matrix units generate all of `B`, then `B ≅ M₂(ℂ)`. -/
def algEquivOfGenerates (hgen : Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) = ⊤) :
    Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] B :=
  AlgEquiv.ofBijective d.toBAlgHom ⟨d.toBAlgHom_injective, by
    intro b
    have hb : b ∈ d.toBAlgHom.range := by rw [d.range_eq_adjoin, hgen]; trivial
    exact hb⟩

theorem algEquivOfGenerates_star
    (hgen : Algebra.adjoin ℂ ({d.p, d.e, d.f, d.q} : Set B) = ⊤)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    d.algEquivOfGenerates hgen Xᴴ = star (d.algEquivOfGenerates hgen X) :=
  d.toBAlgHom_star X

/-! ## Section 25 : the self-adjoint part in matrix-unit coordinates -/

/-- **Section 25.** An element of the generated algebra is self-adjoint precisely when it has
the form `a p + z e + z̄ f + t q` with `a, t` real. -/
theorem hermitian_coordinates (a b c z : ℂ) :
    star (a • d.p + b • d.e + c • d.f + z • d.q) = a • d.p + b • d.e + c • d.f + z • d.q ↔
      (starRingEnd ℂ) a = a ∧ c = (starRingEnd ℂ) b ∧ (starRingEnd ℂ) z = z := by
  have hstar : star (a • d.p + b • d.e + c • d.f + z • d.q)
      = (starRingEnd ℂ) a • d.p + ((starRingEnd ℂ) c) • d.e + ((starRingEnd ℂ) b) • d.f
        + ((starRingEnd ℂ) z) • d.q := by
    simp only [star_add, star_smul, d.star_p, d.star_q, star_e_eq, star_f_eq, RCLike.star_def]
    abel
  rw [hstar]
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4⟩ := d.coeffs_unique h
    refine ⟨h1, ?_, h4⟩
    have h2' := congrArg (starRingEnd ℂ) h2
    simpa using h2'
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h3, h2]
    simp

/-- The self-adjoint elements of the generated algebra, in explicit real coordinates. -/
theorem hermitian_form_isSelfAdjoint (a t : ℝ) (z : ℂ) :
    star ((a : ℂ) • d.p + z • d.e + ((starRingEnd ℂ) z) • d.f + (t : ℂ) • d.q)
      = (a : ℂ) • d.p + z • d.e + ((starRingEnd ℂ) z) • d.f + (t : ℂ) • d.q :=
  (d.hermitian_coordinates a z ((starRingEnd ℂ) z) t).2 ⟨by simp, rfl, by simp⟩

/-- The preimage under `Φ` of a self-adjoint matrix-unit combination is the Hermitian matrix
`!![a, z; z̄, t]`. -/
theorem toBAlgHom_hermMatrix (a t : ℝ) (z : ℂ) :
    d.toBAlgHom !![(a : ℂ), z; (starRingEnd ℂ) z, (t : ℂ)]
      = (a : ℂ) • d.p + z • d.e + ((starRingEnd ℂ) z) • d.f + (t : ℂ) • d.q := by
  simp [toBAlgHom_apply]

/-! ## Section 27 : the diagonal split restriction (recovering the `1+1` carrier) -/

/-- The split unit `ε := p - q`. -/
def eps : B := d.p - d.q

/-- **Section 27.** `ε² = 1`, so the diagonal self-adjoint sector is the split-complex carrier. -/
theorem eps_sq : d.eps * d.eps = 1 := by
  have h : d.eps * d.eps = d.p * d.p - d.p * d.q - d.q * d.p + d.q * d.q := by
    simp only [eps, mul_sub, sub_mul]
    abel
  rw [h, d.p_idem, d.q_idem, d.p_mul_q, d.q_mul_p, ← d.p_add_q]
  abel

theorem star_eps : star d.eps = d.eps := by
  simp only [eps, star_sub, d.star_p, d.star_q]

/-- The diagonal sector is commutative. -/
theorem diagonal_commute (u v u' v' : ℂ) :
    (u • d.p + v • d.q) * (u' • d.p + v' • d.q) = (u' • d.p + v' • d.q) * (u • d.p + v • d.q) := by
  simp [mul_add, add_mul, smul_smul, d.p_idem, d.q_idem, d.p_mul_q, d.q_mul_p, mul_comm]

/-- **Section 27.** The diagonal restriction of `Φ`: `u p + v q` is the image of `diag(u,v)`. -/
theorem toBAlgHom_diagonal (u v : ℂ) :
    d.toBAlgHom !![u, 0; 0, v] = u • d.p + v • d.q := by
  simp [toBAlgHom_apply]

/-! ## Section 28 : what the cross-unit adds -/

/-- **Section 28.** The normalized cross-sector makes the generated algebra noncommutative:
`p e = e ≠ 0 = e p`. -/
theorem p_mul_e_ne_e_mul_p : d.p * d.e ≠ d.e * d.p := by
  rw [d.p_mul_e, d.e_mul_p]
  exact d.e_ne_zero

/-- Without the cross-unit, the algebra generated by `p, q` alone is commutative. -/
theorem adjoin_pq_commutative :
    ∀ x ∈ Algebra.adjoin ℂ ({d.p, d.q} : Set B), ∀ y ∈ Algebra.adjoin ℂ ({d.p, d.q} : Set B),
      Commute x y := by
  have hcomm : ∀ x ∈ ({d.p, d.q} : Set B), ∀ y ∈ ({d.p, d.q} : Set B), Commute x y := by
    rintro x (rfl | rfl) y (rfl | rfl)
    · exact Commute.refl _
    · show d.p * d.q = d.q * d.p
      rw [d.p_mul_q, d.q_mul_p]
    · show d.q * d.p = d.p * d.q
      rw [d.p_mul_q, d.q_mul_p]
    · exact Commute.refl _
  intro x hx y hy
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_
  intro w hw
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx (fun z hz => hcomm w hw z hz)).symm

/-! ## Section 31 : the `*`-operation is determined by the matrix-unit data -/

/-- **Section 31.** A conjugate-linear map agreeing with `†` on the four matrix units agrees
with `*` on the whole generated (= spanned) algebra. -/
theorem star_unique_from_matrixUnits (tau : B → B)
    (hadd : ∀ x y, tau (x + y) = tau x + tau y)
    (hconj : ∀ (c : ℂ) x, tau (c • x) = (starRingEnd ℂ) c • tau x)
    (hp : tau d.p = d.p) (hq : tau d.q = d.q) (he : tau d.e = d.f) (hf : tau d.f = d.e)
    (a b c z : ℂ) :
    tau (a • d.p + b • d.e + c • d.f + z • d.q)
      = star (a • d.p + b • d.e + c • d.f + z • d.q) := by
  rw [hadd, hadd, hadd, hconj, hconj, hconj, hconj, hp, hq, he, hf]
  simp only [star_add, star_smul, d.star_p, d.star_q, star_e_eq, star_f_eq, RCLike.star_def]

end Data

/-! ## Section 24 : the converse witness inside `M₂(ℂ)` -/

open Herm2

/-- **Section 24.** The standard matrix units of `M₂(ℂ)` satisfy all the Section-19 axioms. -/
def matrixData : Data (Matrix (Fin 2) (Fin 2) ℂ) where
  p := PP
  q := PM
  e := E12
  star_p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PP, Matrix.star_apply]
  star_q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [PM, Matrix.star_apply]
  p_idem := PP_sq
  q_idem := PM_sq
  p_mul_q := PP_mul_PM
  q_mul_p := PM_mul_PP
  p_add_q := PP_add_PM
  p_ne_zero := by
    intro h
    have h' := congrFun (congrFun h 0) 0
    simp [PP] at h'
  q_ne_zero := by
    intro h
    have h' := congrFun (congrFun h 1) 1
    simp [PM] at h'
  p_mul_e := PP_mul_E12
  e_mul_q := E12_mul_PM
  q_mul_e := PM_mul_E12
  e_mul_p := E12_mul_PP
  e_mul_f := by
    show E12 * star E12 = PP
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E12, PP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  f_mul_e := by
    show star E12 * E12 = PM
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E12, PM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

theorem matrixData_f : matrixData.f = E21 := by
  show star E12 = E21
  ext i j; fin_cases i <;> fin_cases j <;> simp [E12, E21, Matrix.star_apply]

/-! ## Section 26 : the quadratic norm in matrix-unit coordinates -/

/-- **Section 26.** The transported quadratic norm on the self-adjoint part:
`N(a p + z e + z̄ f + t q) = a t - |z|²`. -/
theorem norm_eq_ad_sub_normSq (a t : ℝ) (z : ℂ) :
    (!![(a : ℂ), z; (starRingEnd ℂ) z, (t : ℂ)]).det = ((a * t - Complex.normSq z : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
  ring

/-- **Section 26.** In Minkowski coordinates `a = T + Z`, `t = T - Z`, `z = X - iY`, the
matrix-unit norm is the `(1,3)` Minkowski form. -/
theorem norm_minkowski_coords (T X Y Z : ℝ) :
    ((T + Z) * (T - Z) - Complex.normSq ((X : ℂ) - (Y : ℝ) * Complex.I))
      = T ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2 := by
  simp [Complex.normSq_apply]
  ring

/-- **Section 27.** With `z = 0` the norm degenerates to the `1+1` split form `u v`. -/
theorem norm_diagonal (u v : ℝ) :
    (!![(u : ℂ), 0; (starRingEnd ℂ) (0 : ℂ), (v : ℂ)]).det = ((u * v : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of]
  simp

end MatrixUnits
