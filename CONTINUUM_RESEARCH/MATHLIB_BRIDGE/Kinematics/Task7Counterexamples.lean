import Kinematics.CompatibilityImports
import Kinematics.Task7Sectors

/-!
# Task 7, Part C5 : counterexamples delimiting the sector hypotheses

Three explicit `*`-algebras show which hypotheses of Part C carry the real information.

1. `Deg` — a four-dimensional unital complex `*`-algebra with two complementary self-adjoint
   idempotents, a nonzero cross element with the full support relations, **and all four
   corners one-dimensional**, in which nevertheless `e e† = 0`.  So the corner-dimension
   interface of C4 does *not* imply the matrix-unit table: nondegeneracy of the star is an
   independent assumption.  `Deg` is not `*`-isomorphic to `M₂(ℂ)`.

2. `M2G` — the algebra `M₂(ℂ)` with the *indefinite* involution `X ↦ G Xᴴ G`,
   `G = diag(1,-1)`.  All hypotheses of Part C hold, the corners are one-dimensional, and
   `e e⋆ = -p`: the scalar `α` is real (as proved in `Sectors.alpha_isReal`) but **negative**.
   Hence `α > 0` cannot be derived; it is exactly the positivity input.

3. `M₃(ℂ)` with the non-minimal projection `p = diag(1,1,0)`: the support relations hold for
   `e = E₁₃ ≠ 0`, but `e e† = E₁₁` is not a scalar multiple of `p`.  This isolates the
   corner-dimension condition as the hypothesis that encodes "rank two".
-/

noncomputable section

open Matrix Complex
open scoped ComplexOrder

namespace Task7
namespace Counterexample


/-! ## 1. A four-dimensional `*`-algebra with one-dimensional corners and `e e† = 0` -/

/-- Underlying space of the degenerate corner algebra: coordinates `(a, b, c, d)` of
`a p + b q + c e + d f`. -/
def Deg : Type := Fin 4 → ℂ

namespace Deg

set_option backward.isDefEq.respectTransparency false

instance : AddCommGroup Deg := inferInstanceAs (AddCommGroup (Fin 4 → ℂ))

instance : Mul Deg :=
  ⟨fun x y => ![x 0 * y 0, x 1 * y 1, x 0 * y 2 + x 2 * y 1, x 1 * y 3 + x 3 * y 0]⟩

instance : One Deg := ⟨![1, 1, 0, 0]⟩

@[simp] theorem mul_apply (x y : Deg) :
    (x * y : Deg) = ![x 0 * y 0, x 1 * y 1, x 0 * y 2 + x 2 * y 1, x 1 * y 3 + x 3 * y 0] := rfl

@[simp] theorem one_apply' : (1 : Deg) = ![1, 1, 0, 0] := rfl

@[simp] theorem zero_apply' (i : Fin 4) : (0 : Deg) i = 0 := rfl

@[simp] theorem add_apply' (x y : Deg) (i : Fin 4) : (x + y) i = x i + y i := rfl

instance : Ring Deg where
  __ := (inferInstance : AddCommGroup Deg)
  mul_assoc x y z := by
    funext i; fin_cases i <;> simp <;> ring
  one_mul x := by funext i; fin_cases i <;> simp
  mul_one x := by funext i; fin_cases i <;> simp
  left_distrib x y z := by funext i; fin_cases i <;> simp <;> ring
  right_distrib x y z := by funext i; fin_cases i <;> simp <;> ring
  zero_mul x := by funext i; fin_cases i <;> simp
  mul_zero x := by funext i; fin_cases i <;> simp

/-- The scalars, embedded diagonally. -/
def scalarHom : ℂ →+* Deg where
  toFun c := ![c, c, 0, 0]
  map_one' := rfl
  map_mul' c c' := by funext i; fin_cases i <;> simp
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' c c' := by funext i; fin_cases i <;> simp

instance : Algebra ℂ Deg :=
  scalarHom.toAlgebra' (by
    intro c x
    funext i
    fin_cases i <;> simp [scalarHom] <;> ring)

@[simp] theorem smul_apply (c : ℂ) (x : Deg) (i : Fin 4) : (c • x) i = c * x i := by
  have : c • x = scalarHom c * x := Algebra.smul_def c x
  rw [this]
  fin_cases i <;> simp [scalarHom]

instance : StarRing Deg where
  star x := ![starRingEnd ℂ (x 0), starRingEnd ℂ (x 1), starRingEnd ℂ (x 3),
    starRingEnd ℂ (x 2)]
  star_involutive x := by funext i; fin_cases i <;> simp
  star_mul x y := by funext i; fin_cases i <;> simp <;> ring
  star_add x y := by funext i; fin_cases i <;> simp

@[simp] theorem star_apply (x : Deg) :
    (star x : Deg) = ![starRingEnd ℂ (x 0), starRingEnd ℂ (x 1), starRingEnd ℂ (x 3),
      starRingEnd ℂ (x 2)] := rfl

instance : StarModule ℂ Deg where
  star_smul c x := by funext i; fin_cases i <;> simp

/-- First sector. -/
def p : Deg := ![1, 0, 0, 0]
/-- Second sector. -/
def q : Deg := ![0, 1, 0, 0]
/-- Cross element. -/
def e : Deg := ![0, 0, 1, 0]

theorem star_p : star p = p := by funext i; fin_cases i <;> simp [p]
theorem p_idem : p * p = p := by funext i; fin_cases i <;> simp [p]
theorem p_add_q : p + q = 1 := by funext i; fin_cases i <;> simp [p, q]
theorem p_ne_zero : p ≠ 0 := by
  intro h; have := congrFun h 0; simp [p] at this
theorem q_ne_zero : q ≠ 0 := by
  intro h; have := congrFun h 1; simp [q] at this
theorem e_ne_zero : e ≠ 0 := by
  intro h; have := congrFun h 2; simp [e] at this
theorem p_mul_e : p * e = e := by funext i; fin_cases i <;> simp [p, e]
theorem e_mul_q : e * q = e := by funext i; fin_cases i <;> simp [e, q]

/-- All four corners are one-dimensional: `pBp = ℂp`. -/
theorem corner_p (x : Deg) : p * x * p = (x 0) • p := by
  funext i; fin_cases i <;> simp [p]

/-- `qBq = ℂq`. -/
theorem corner_q (x : Deg) : q * x * q = (x 1) • q := by
  funext i; fin_cases i <;> simp [q]

/-- `pBq = ℂe`. -/
theorem corner_pq (x : Deg) : p * x * q = (x 2) • e := by
  funext i; fin_cases i <;> simp [p, q, e]

/-- `qBp = ℂe†`. -/
theorem corner_qp (x : Deg) : q * x * p = (x 3) • star e := by
  funext i; fin_cases i <;> simp [p, q, e]

/-- **The obstruction.**  Despite all of the above, the cross channel is degenerate. -/
theorem e_mul_star_e : e * star e = 0 := by
  funext i; fin_cases i <;> simp [e]

/-- Consequently no rescaling of `e` can produce `ẽ ẽ† = p`. -/
theorem no_normalization (c : ℂ) : (c • e) * star (c • e) ≠ p := by
  intro h
  have hz : (c • e) * star (c • e) = 0 := by
    rw [star_smul, smul_mul_smul_comm, e_mul_star_e, smul_zero]
  rw [hz] at h
  exact p_ne_zero h.symm

/-- `Deg` is not `*`-isomorphic to `M₂(ℂ)`: it has a nonzero element `x` with `x x† = 0`,
which is impossible in `M₂(ℂ)`. -/
theorem not_starAlgEquiv_matrix :
    IsEmpty (Deg ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  intro φ
  have hne : φ e ≠ 0 := by
    intro h
    exact e_ne_zero (by simpa using (map_eq_zero_iff φ φ.injective).1 h)
  have h0 : φ e * (φ e)ᴴ = 0 := by
    have : φ e * star (φ e) = φ (e * star e) := by
      rw [map_mul, map_star]
    rw [show ((φ e)ᴴ : Matrix (Fin 2) (Fin 2) ℂ) = star (φ e) from rfl, this, e_mul_star_e,
      map_zero]
  have hH : ((φ e)ᴴ : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    have hz := Matrix.conjTranspose_mul_self_eq_zero (A := (φ e)ᴴ)
    simp only [Matrix.conjTranspose_conjTranspose] at hz
    exact hz.1 h0
  exact hne (by simpa using congrArg Matrix.conjTranspose hH)

end Deg

/-! ## 2. An indefinite involution on `M₂(ℂ)` : the scalar `α` can be negative -/

namespace SignStar

/-- The signature matrix `G = diag(1,-1)`. -/
def G : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem G_mul_G : G * G = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply, Fin.sum_univ_succ]

theorem G_conjTranspose : Gᴴ = G := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [G]

/-- The indefinite involution `X ↦ G X† G`. -/
def starG (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := G * Xᴴ * G

/-- `starG` is an involution. -/
theorem starG_involutive (X : Matrix (Fin 2) (Fin 2) ℂ) : starG (starG X) = X := by
  unfold starG
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, G_conjTranspose,
    ← Matrix.mul_assoc G G (X * G), G_mul_G, Matrix.one_mul, Matrix.mul_assoc, G_mul_G,
    Matrix.mul_one]

/-- `starG` reverses products. -/
theorem starG_antimul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    starG (X * Y) = starG Y * starG X := by
  unfold starG
  rw [Matrix.conjTranspose_mul]
  have hexp : (G * Yᴴ * G) * (G * Xᴴ * G) = G * Yᴴ * (G * G) * Xᴴ * G := by
    simp only [Matrix.mul_assoc]
  rw [hexp, G_mul_G]
  simp only [Matrix.mul_assoc, Matrix.mul_one]

theorem starG_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) : starG (X + Y) = starG X + starG Y := by
  unfold starG
  rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]

/-- `starG` is conjugate linear. -/
theorem starG_smul (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    starG (c • X) = (starRingEnd ℂ) c • starG X := by
  unfold starG
  rw [Matrix.conjTranspose_smul]
  simp

/-- Both sectors are `starG`-self-adjoint. -/
theorem starG_PP : starG Herm2.PP = Herm2.PP := by
  unfold starG
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, Herm2.PP, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct]

theorem starG_PM : starG Herm2.PM = Herm2.PM := by
  unfold starG
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, Herm2.PM, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct]

/-- The corners are one-dimensional: `p M₂(ℂ) p = ℂ p`. -/
theorem corner_PP (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Herm2.PP * X * Herm2.PP = (X 0 0) • Herm2.PP := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Herm2.PP, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct]

/-- **The obstruction.**  With this involution `e e⋆ = -p`: the scalar `α` is real, as the
general theory demands (`Sectors.alpha_isReal`), but it is *negative*, so no rescaling can
normalize the cross channel.  Positivity of `α` is therefore an independent input, coming
from positivity of the involution, not from the algebraic relations. -/
theorem E12_mul_starG_E12 : Herm2.E12 * starG Herm2.E12 = ((-1 : ℂ)) • Herm2.PP := by
  unfold starG
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [G, Herm2.E12, Herm2.PP, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul,
      dotProduct]

/-- No rescaling can normalize a negative `α`. -/
theorem no_normalization (c : ℂ) :
    (c • Herm2.E12) * starG (c • Herm2.E12) ≠ Herm2.PP := by
  intro h
  rw [starG_smul, Matrix.smul_mul, Matrix.mul_smul, E12_mul_starG_E12, smul_smul,
    smul_smul] at h
  have hcoord := congrFun (congrFun h 0) 0
  simp [Herm2.PP] at hcoord
  have hnn : (Complex.normSq c : ℂ) = -1 := by
    rw [← Complex.mul_conj]
    linear_combination -hcoord
  have := congrArg Complex.re hnn
  simp at this
  nlinarith [Complex.normSq_nonneg c]

end SignStar

/-! ## 3. A non-minimal projection : the corner condition encodes "rank two" -/

namespace Rank3

/-- `p = diag(1,1,0)` inside `M₃(ℂ)`. -/
def p : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
/-- `q = diag(0,0,1)`. -/
def q : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
/-- `e = E₁₃`. -/
def e : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]

theorem star_p : star p = p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p]

theorem p_idem : p * p = p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p, Matrix.mul_apply, Fin.sum_univ_succ]

theorem p_add_q : p + q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p, q]

theorem p_mul_e : p * e = e := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [p, e, Matrix.mul_apply, Fin.sum_univ_succ]

theorem e_mul_q : e * q = e := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e, q, Matrix.mul_apply, Fin.sum_univ_succ]

theorem e_ne_zero : e ≠ 0 := by
  intro h; have := congrFun (congrFun h 0) 2; simp [e] at this

/-- **The obstruction.**  Here `e e† = E₁₁` is *not* a scalar multiple of `p`, because the
corner `pM₃(ℂ)p ≅ M₂(ℂ)` is not one-dimensional.  So the corner-dimension hypothesis of C4
is exactly what encodes "rank two"; the support relations alone do not. -/
theorem e_mul_star_e_not_scalar : ∀ c : ℂ, e * star e ≠ c • p := by
  intro c h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [e, p, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose] at h00 h11
  rw [← h11] at h00
  exact one_ne_zero h00

end Rank3

end Counterexample
end Task7
