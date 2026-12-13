import Kinematics.CompatibilityImports
import Kinematics.Task11LorentzClifford

/-!
# Task 11, Phase IV, obligation E1 (completion) : `Cl⁰(q_N) ≅ Cl₃(ℝ)`

Phase IV constructed the canonical algebra map

`Task11.evenToCl3 : Cl⁰(q_N) →ₐ[ℝ] Cl₃(ℝ)`

from the universal property of the even Clifford algebra, and proved it **surjective**.
Injectivity was left open (`NOT_YET_FORMALIZED` in the Phase-IV checkpoint).  This module
closes that gap by constructing the inverse map explicitly, again from a universal
property and from project data only:

`Task11.cl3ToEven : Cl₃(ℝ) →ₐ[ℝ] Cl⁰(q_N)`,  `e_i ↦ γ_i γ_0`,

where `γ = ι q_N` and `γ_0 = ι q_N 1_𝒮`.  That this is well defined is the computation
`(γ_v γ_0)² = -q_N(γ_v) q_N(γ_0) = +|v|² = q3 v`, which uses only the orthogonality of the
intrinsic unit `1_𝒮` to the spatial directions and the two squares `q_N(1_𝒮) = +1`,
`q_N(0,v) = -|v|²` (`Task11.lorentz_square_convention`).

The composite `cl3ToEven ∘ evenToCl3` is the identity on generators, hence the identity
(`CliffordAlgebra.even.algHom_ext`), so `evenToCl3` is injective; with the Phase-IV
surjectivity this gives the algebra isomorphism

`Task11.evenEquivCl3 : Cl⁰(q_N) ≃ₐ[ℝ] Cl₃(ℝ)`.

The textbook fact `Cl⁰_{1,3} ≅ Cl_{3,0}` is therefore **derived** in the project's own
conventions, not assumed; no matrix model, no Pauli algebra and no `M₂(ℂ)` occurs.

Status ledger: `DERIVED`.
-/

noncomputable section

open CliffordAlgebra

namespace Task11

open Task9 Task10

/-! ## The intrinsic unit and the spatial directions inside `Cl(q_N)` -/

/-- The spatial embedding `v ↦ (0, v)` of `V` into the carrier, as a linear map. -/
def spatL : (Fin 3 → ℝ) →ₗ[ℝ] Spin := LinearMap.inr ℝ ℝ (Fin 3 → ℝ)

@[simp] theorem spatL_apply (v : Fin 3 → ℝ) : spatL v = ((0 : ℝ), v) := rfl

theorem qN_spatL (v : Fin 3 → ℝ) : qN (spatL v) = -(sip v v) := by
  rw [spatL_apply, qN_apply]
  simp [NS]

theorem qN_sOne : qN sOne = 1 := by
  rw [qN_apply]
  simp [sOne, NS, sip]

/-- The intrinsic unit is `B`-orthogonal to every spatial direction, so the two Clifford
generators anticommute. -/
theorem polar_spatL_sOne (v : Fin 3 → ℝ) :
    QuadraticMap.polar (⇑qN) (spatL v) sOne = 0 := by
  simp only [QuadraticMap.polar, qN_apply, spatL_apply, sOne, NS, sip]
  simp
  ring

theorem gamma_anticomm (v : Fin 3 → ℝ) :
    ι qN sOne * ι qN (spatL v) = -(ι qN (spatL v) * ι qN sOne) := by
  have h := ι_mul_ι_add_swap (Q := qN) (spatL v) sOne
  rw [polar_spatL_sOne, map_zero] at h
  linear_combination (norm := abel) h

/-! ## The inverse map -/

/-- The image of a spatial direction: `v ↦ γ_v γ_0`, an element of the even subalgebra. -/
def clAsp : (Fin 3 → ℝ) →ₗ[ℝ] (CliffordAlgebra.even qN) :=
  (((CliffordAlgebra.even.ι qN).bilin).flip sOne).comp spatL

theorem clAsp_coe (v : Fin 3 → ℝ) :
    ((clAsp v : CliffordAlgebra.even qN) : CliffordAlgebra qN)
      = ι qN (spatL v) * ι qN sOne := rfl

/-- The Clifford condition for the inverse map: `(γ_v γ_0)² = q3 v`. -/
theorem clAsp_sq (v : Fin 3 → ℝ) :
    clAsp v * clAsp v = algebraMap ℝ (CliffordAlgebra.even qN) (q3 v) := by
  apply Subtype.ext
  push_cast [clAsp_coe]
  have h0 : ι qN sOne * ι qN sOne = algebraMap ℝ (CliffordAlgebra qN) 1 := by
    rw [ι_sq_scalar, qN_sOne]
  have hv : ι qN (spatL v) * ι qN (spatL v)
      = algebraMap ℝ (CliffordAlgebra qN) (-(sip v v)) := by
    rw [ι_sq_scalar, qN_spatL]
  calc ι qN (spatL v) * ι qN sOne * (ι qN (spatL v) * ι qN sOne)
      = ι qN (spatL v) * (ι qN sOne * ι qN (spatL v)) * ι qN sOne := by
        simp only [mul_assoc]
    _ = -(ι qN (spatL v) * ι qN (spatL v) * (ι qN sOne * ι qN sOne)) := by
        rw [gamma_anticomm]
        simp only [mul_assoc, mul_neg, neg_mul]
    _ = algebraMap ℝ (CliffordAlgebra qN) (sip v v) := by
        rw [hv, h0, ← map_mul]
        simp
    _ = algebraMap ℝ (CliffordAlgebra qN) (q3 v) := by
        congr 1

/-- **E1 (completion).**  The canonical algebra map `Cl₃(ℝ) → Cl⁰(q_N)` sending a spatial
generator `e_i` to `γ_i γ_0`. -/
def cl3ToEven : Cl3 →ₐ[ℝ] (CliffordAlgebra.even qN) :=
  CliffordAlgebra.lift q3 ⟨clAsp, clAsp_sq⟩

@[simp] theorem cl3ToEven_ι (v : Fin 3 → ℝ) : cl3ToEven (ι q3 v) = clAsp v :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-! ## The two maps are mutually inverse -/

theorem cl3ToEven_evenToCl3_bilin (x y : Spin) :
    cl3ToEven (evenToCl3 ((CliffordAlgebra.even.ι qN).bilin x y))
      = (CliffordAlgebra.even.ι qN).bilin x y := by
  rw [evenToCl3_ι]
  have hx : spinToCl x = algebraMap ℝ Cl3 x.1 + ι q3 x.2 := rfl
  have hy : spinToClBar y = algebraMap ℝ Cl3 y.1 - ι q3 y.2 := rfl
  rw [hx, hy, map_mul, map_add, map_sub, AlgHom.commutes, AlgHom.commutes,
    cl3ToEven_ι, cl3ToEven_ι]
  apply Subtype.ext
  push_cast [clAsp_coe]
  -- write the Clifford images of `x` and `y` through the unit and the spatial parts
  have hxd : x = x.1 • sOne + spatL x.2 := by
    apply Prod.ext <;> simp [sOne, spatL]
  have hyd : y = y.1 • sOne + spatL y.2 := by
    apply Prod.ext <;> simp [sOne, spatL]
  have hxs : ι qN x = algebraMap ℝ (CliffordAlgebra qN) x.1 * ι qN sOne + ι qN (spatL x.2) := by
    conv_lhs => rw [hxd]
    rw [map_add, map_smul, Algebra.smul_def]
  have hys : ι qN y = algebraMap ℝ (CliffordAlgebra qN) y.1 * ι qN sOne + ι qN (spatL y.2) := by
    conv_lhs => rw [hyd]
    rw [map_add, map_smul, Algebra.smul_def]
  set g0 := ι qN sOne with hg0
  set a := ι qN (spatL x.2) with ha
  set b := ι qN (spatL y.2) with hb
  have h0 : g0 * g0 = 1 := by
    rw [hg0, ι_sq_scalar, qN_sOne, map_one]
  have hca : g0 * a = -(a * g0) := gamma_anticomm x.2
  have hcb : g0 * b = -(b * g0) := gamma_anticomm y.2
  have hcomy0 : algebraMap ℝ (CliffordAlgebra qN) y.1 * g0
      = g0 * algebraMap ℝ (CliffordAlgebra qN) y.1 := Algebra.commutes _ _
  have hbil : ((((CliffordAlgebra.even.ι qN).bilin x) y : CliffordAlgebra.even qN)
      : CliffordAlgebra qN) = ι qN x * ι qN y := rfl
  rw [hbil, hxs, hys]
  set X := algebraMap ℝ (CliffordAlgebra qN) x.1 with hX
  set Y := algebraMap ℝ (CliffordAlgebra qN) y.1 with hY
  have hgY : g0 * Y = Y * g0 := hcomy0.symm
  have hL : (X + a * g0) * (Y - b * g0) = X * Y - X * (b * g0) + a * (Y * g0) + a * b := by
    calc (X + a * g0) * (Y - b * g0)
        = X * Y - X * (b * g0) + a * (g0 * Y) - a * ((g0 * b) * g0) := by noncomm_ring
      _ = X * Y - X * (b * g0) + a * (Y * g0) + a * (b * (g0 * g0)) := by
          rw [hcb, hgY]; noncomm_ring
      _ = X * Y - X * (b * g0) + a * (Y * g0) + a * b := by rw [h0, mul_one]
  have hR : (X * g0 + a) * (Y * g0 + b)
      = X * (Y * (g0 * g0)) + X * (g0 * b) + a * (Y * g0) + a * b := by
    calc (X * g0 + a) * (Y * g0 + b)
        = X * (g0 * Y) * g0 + X * (g0 * b) + a * (Y * g0) + a * b := by noncomm_ring
      _ = X * (Y * (g0 * g0)) + X * (g0 * b) + a * (Y * g0) + a * b := by
          rw [hgY]; noncomm_ring
  rw [hL, hR, h0, hcb]
  noncomm_ring

/-- `cl3ToEven` is a left inverse of `evenToCl3`. -/
theorem cl3ToEven_comp_evenToCl3 :
    cl3ToEven.comp evenToCl3 = AlgHom.id ℝ (CliffordAlgebra.even qN) :=
  CliffordAlgebra.even.algHom_ext qN <| EvenHom.ext <| LinearMap.ext₂ <|
    fun x y => cl3ToEven_evenToCl3_bilin x y

theorem cl3ToEven_evenToCl3 (a : CliffordAlgebra.even qN) :
    cl3ToEven (evenToCl3 a) = a := by
  have h := congrArg (fun f : (CliffordAlgebra.even qN) →ₐ[ℝ] (CliffordAlgebra.even qN) => f a)
    cl3ToEven_comp_evenToCl3
  simpa using h

/-- **E1 (completion).**  `evenToCl3` is injective. -/
theorem evenToCl3_injective : Function.Injective evenToCl3 :=
  Function.LeftInverse.injective cl3ToEven_evenToCl3

theorem evenToCl3_bijective : Function.Bijective evenToCl3 :=
  ⟨evenToCl3_injective, evenToCl3_surjective⟩

/-- **E1 (completion).**  The even part of the intrinsic Lorentz Clifford algebra is
isomorphic, as a real algebra, to the Task-9 Euclidean Clifford algebra of the spatial
part: `Cl⁰(q_N) ≅ Cl₃(ℝ)`.  Derived, not assumed. -/
def evenEquivCl3 : (CliffordAlgebra.even qN) ≃ₐ[ℝ] Cl3 :=
  AlgEquiv.ofBijective evenToCl3 evenToCl3_bijective

@[simp] theorem evenEquivCl3_apply (a : CliffordAlgebra.even qN) :
    evenEquivCl3 a = evenToCl3 a := rfl

end Task11
