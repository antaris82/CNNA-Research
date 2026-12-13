import Kinematics.CompatibilityImports
import Kinematics.Task15Maxwell

/-!
# Task 15, Stage IV : the quadratic density and its nonuniqueness

Stage III (`Task15.second_equation_independent`) showed that `d⋆F = 0` is *not* a consequence
of the frozen baseline together with the potential representation.  The standard route to it
is a variational principle for a quadratic functional `F ↦ ∫ F ∧ ⋆F`.  Stage IV asks whether
that functional is itself singled out by the existing data.

This module answers the *algebraic* part of the question, which is the part that can be
settled without any theory of integration.

## What is available

The frozen data give a canonical bilinear pairing on bivectors,

`pairB z w = ⟨mus z, w⟩`,

where `mus : Λ²𝒮 → Λ²𝒮*` is the musical transport of `B` built in `Task15Hodge2Form` and
`toDual` is the canonical evaluation of an alternating 2-form against `Λ²𝒮`.  On
decomposables it is the usual induced form
`⟨x∧y, u∧v⟩ = B(x,u)B(y,v) − B(x,v)B(y,u)` (`pairB_wedge`), and it is invariant under the
intrinsic Lorentz group on decomposables (`pairB_GLor_wedge`).

Composing with the frozen Hodge operator gives a *second* quadratic expression,
`z ↦ pairB z (⋆z)` — the analogue of the topological density `F ∧ F`.

## What is proved

`quadratic_density_not_unique` : the two quadratic densities

`L₁ z = pairB z z`   (the analogue of `F ∧ ⋆F`)
`L₂ z = pairB z (⋆z)` (the analogue of `F ∧ F`)

are **linearly independent** as functions on `Λ²𝒮`.  Hence the frozen data do not single out
one quadratic density: they supply at least a two-parameter family
`a·L₁ + b·L₂`, and an overall normalization on top of that.

Consequently the action of Stage IV is a `DISCRETE_CHOICE`/`NEW_INPUT_REQUIRED` item, not a
derived object; the report records the finer classification.
-/

noncomputable section

namespace Task15

open Task9 Task10

/-! ## The canonical pairing on bivectors -/

/-- **The `B`-induced pairing on `Λ²𝒮`,** obtained by transporting the second slot with the
musical isomorphism and evaluating.  No new datum enters: only `B` and the exterior power. -/
def pairB (z w : ⋀[ℝ]^2 Spin) : ℝ := toDual (mus z) w

@[simp] theorem pairB_wedge (x y u v : Spin) :
    pairB (wedge x y) (wedge u v) = BS x u * BS y v - BS x v * BS y u := by
  simp [pairB]

/-- Additivity of the canonical evaluation in the form slot. -/
theorem toDual_add (psi phi : Spin [⋀^Fin 2]→L[ℝ] ℝ) :
    toDual (psi + phi) = toDual psi + toDual phi := by
  simp only [toDual]
  rw [show (psi + phi).toAlternatingMap = psi.toAlternatingMap + phi.toAlternatingMap from rfl,
    map_add]

theorem pairB_add_left (z z' w : ⋀[ℝ]^2 Spin) :
    pairB (z + z') w = pairB z w + pairB z' w := by
  simp only [pairB, map_add, toDual_add, LinearMap.add_apply]

theorem pairB_add_right (z w w' : ⋀[ℝ]^2 Spin) :
    pairB z (w + w') = pairB z w + pairB z w' := by
  simp only [pairB, map_add]

theorem pairB_neg_right (z w : ⋀[ℝ]^2 Spin) : pairB z (-w) = -pairB z w := by
  simp only [pairB, map_neg]

/-- **Lorentz invariance on decomposables.**  Only `GLor_BS` is used. -/
theorem pairB_GLor_wedge {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) (x y u v : Spin) :
    pairB (wedge (F x) (F y)) (wedge (F u) (F v)) = pairB (wedge x y) (wedge u v) := by
  simp only [pairB_wedge, GLor_BS hF]

/-! ## The two quadratic densities -/

/-- The analogue of the Maxwell density `F ∧ ⋆F`. -/
def dens1 (z : ⋀[ℝ]^2 Spin) : ℝ := pairB z z

/-- The analogue of the topological density `F ∧ F`. -/
def dens2 (z : ⋀[ℝ]^2 Spin) : ℝ := pairB z (hodgeStar z)

/-- The electric frame bivector `1 ∧ e₀`. -/
def zE : ⋀[ℝ]^2 Spin := wedge sOne (bvec 0)

/-- The magnetic frame bivector `e₁ ∧ e₂`. -/
def zM : ⋀[ℝ]^2 Spin := wedge (bvec 1) (bvec 2)

theorem pairB_zE_zE : pairB zE zE = -1 := by
  simp [zE, BS_one_one, BS_one_bvec, BS_bvec_one, BS_bvec_bvec]

theorem pairB_zE_zM : pairB zE zM = 0 := by
  simp [zE, zM, BS_one_bvec, BS_bvec_bvec]

theorem pairB_zM_zE : pairB zM zE = 0 := by
  simp [zE, zM, BS_bvec_one, BS_bvec_bvec]

theorem pairB_zM_zM : pairB zM zM = 1 := by
  simp [zM, BS_bvec_bvec]

theorem hodgeStar_zE : hodgeStar zE = -zM := by
  simp [zE, zM, hodgeFun_one_bvec0]

theorem hodgeStar_zM : hodgeStar zM = zE := by
  simp [zE, zM, hodgeFun_bvec12]

theorem dens1_zE : dens1 zE = -1 := pairB_zE_zE

theorem dens2_zE : dens2 zE = 0 := by
  simp [dens2, hodgeStar_zE, pairB_neg_right, pairB_zE_zM]

theorem dens1_sum : dens1 (zE + zM) = 0 := by
  simp only [dens1, pairB_add_left, pairB_add_right, pairB_zE_zE, pairB_zE_zM, pairB_zM_zE,
    pairB_zM_zM]
  ring

theorem dens2_sum : dens2 (zE + zM) = -2 := by
  have hs : hodgeStar (zE + zM) = -zM + zE := by
    rw [map_add, hodgeStar_zE, hodgeStar_zM]
  simp only [dens2, hs, pairB_add_left, pairB_add_right, pairB_neg_right, pairB_zE_zE,
    pairB_zE_zM, pairB_zM_zE, pairB_zM_zM]
  ring

/-- **Stage IV main statement.**  The two quadratic densities available from the frozen data
are linearly independent: no nonzero linear combination of them vanishes identically.

Therefore the frozen baseline does not select a single quadratic density (let alone a single
action functional): it supplies a two-parameter family, before any question of overall
normalization, integration domain or boundary condition is even raised. -/
theorem quadratic_density_not_unique (a b : ℝ)
    (h : ∀ z : ⋀[ℝ]^2 Spin, a * dens1 z + b * dens2 z = 0) : a = 0 ∧ b = 0 := by
  have h1 := h zE
  rw [dens1_zE, dens2_zE] at h1
  have ha : a = 0 := by linarith
  have h2 := h (zE + zM)
  rw [dens1_sum, dens2_sum] at h2
  constructor
  · exact ha
  · linarith

/-- **Normalization is free.**  Rescaling a density by any nonzero factor gives a density
with exactly the same zero set, so nothing in the frozen data fixes the coefficient. -/
theorem density_normalization_free {t : ℝ} (ht : t ≠ 0) (z : ⋀[ℝ]^2 Spin) :
    t * dens1 z = 0 ↔ dens1 z = 0 := by
  simp [ht]

end Task15
