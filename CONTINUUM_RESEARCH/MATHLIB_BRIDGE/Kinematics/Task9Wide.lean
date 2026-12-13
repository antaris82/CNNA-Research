import Kinematics.CompatibilityImports
import Kinematics.Task9Freeze

/-!
# Task 9, Part B : orientation is a discrete component selection

`G_wide` (`Task8.JordanConeAutWide`) is the group of real-linear self-equivalences of the
Jordan carrier preserving the intrinsic norm `N_intr` and the intrinsic square cone `𝒞_J`.
`G_proper` (`Task8.JordanConeAut`) is the subgroup with real determinant `+1`.

We prove:

* **B1** `(det_ℝ F)² = 1` for every `F ∈ G_wide`, hence `det_ℝ F ∈ {±1}`;
* **B2** the determinant-sign homomorphism `ε : G_wide → ℤˣ ≅ C₂` has kernel exactly
  `G_proper`, is surjective (witness: the `Y`-reflection), and therefore
  `G_wide / G_proper ≅ C₂`;
* **B3** consequently orientation is a `DISCRETE_COMPONENT_SELECTION`: the two cosets are
  `G_proper` and `reflY · G_proper`, and no intrinsic datum of the frozen layer singles one
  of them out (Task 8, `orientation_not_derived`).
-/

noncomputable section

open Matrix Herm2 Mink4

namespace Task9

/-! ## B1 : the determinant of a wide element squares to one -/

/-- **B1.** Every element of the wide intrinsic group has real determinant with square `1`.
The proof uses only norm preservation (which transports to the Lorentz condition
`LᵀJL = J`, whence `det² = 1`). -/
theorem det_sq_of_wide {F : Herm ≃ₗ[ℝ] Herm} (hF : F ∈ Task8.JordanConeAutWide) :
    (LinearMap.det (F : Herm →ₗ[ℝ] Herm)) ^ 2 = 1 := by
  have hdet := (Task8.nintr_preserving_iff_det_preserving F).1 hF.1
  have hL : IsLorentz (Carrier.matOf F) := Carrier.matOf_isLorentz hdet
  have := hL.det_sq
  rwa [Carrier.det_matOf] at this

/-- **B1 (consequence).** `det_ℝ F = 1` or `det_ℝ F = -1`. -/
theorem det_eq_one_or_neg_one_of_wide {F : Herm ≃ₗ[ℝ] Herm} (hF : F ∈ Task8.JordanConeAutWide) :
    LinearMap.det (F : Herm →ₗ[ℝ] Herm) = 1 ∨ LinearMap.det (F : Herm →ₗ[ℝ] Herm) = -1 := by
  have h := det_sq_of_wide hF
  have : (LinearMap.det (F : Herm →ₗ[ℝ] Herm) - 1) * (LinearMap.det (F : Herm →ₗ[ℝ] Herm) + 1)
      = 0 := by nlinarith [h]
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; linarith

/-! ## B2 : the exact `C₂` quotient -/

/-- The determinant sign of a carrier map, valued in `ℤˣ ≅ C₂`. -/
def detSign (F : Herm ≃ₗ[ℝ] Herm) : ℤˣ :=
  if LinearMap.det (F : Herm →ₗ[ℝ] Herm) = 1 then 1 else -1

theorem detSign_eq_one_iff {F : Herm ≃ₗ[ℝ] Herm} :
    detSign F = 1 ↔ LinearMap.det (F : Herm →ₗ[ℝ] Herm) = 1 := by
  unfold detSign
  split_ifs with h
  · simp [h]
  · simp [h]

theorem det_mul (F G : Herm ≃ₗ[ℝ] Herm) :
    LinearMap.det ((F * G : Herm ≃ₗ[ℝ] Herm) : Herm →ₗ[ℝ] Herm)
      = LinearMap.det (F : Herm →ₗ[ℝ] Herm) * LinearMap.det (G : Herm →ₗ[ℝ] Herm) := by
  have : ((F * G : Herm ≃ₗ[ℝ] Herm) : Herm →ₗ[ℝ] Herm)
      = (F : Herm →ₗ[ℝ] Herm) ∘ₗ (G : Herm →ₗ[ℝ] Herm) := rfl
  rw [this, LinearMap.det_comp]

/-- **B2 (the determinant-sign homomorphism).** `ε : G_wide → ℤˣ`. -/
def eps : Task8.JordanConeAutWide →* ℤˣ where
  toFun F := detSign (F : Herm ≃ₗ[ℝ] Herm)
  map_one' := by
    simp [detSign]
  map_mul' F G := by
    have hF := det_eq_one_or_neg_one_of_wide F.2
    have hG := det_eq_one_or_neg_one_of_wide G.2
    have hFG : LinearMap.det (((F * G : Task8.JordanConeAutWide) : Herm ≃ₗ[ℝ] Herm)
        : Herm →ₗ[ℝ] Herm)
        = LinearMap.det ((F : Herm ≃ₗ[ℝ] Herm) : Herm →ₗ[ℝ] Herm) *
          LinearMap.det ((G : Herm ≃ₗ[ℝ] Herm) : Herm →ₗ[ℝ] Herm) :=
      det_mul _ _
    show detSign _ = detSign _ * detSign _
    unfold detSign
    rcases hF with hF | hF <;> rcases hG with hG | hG <;>
      norm_num [hFG, hF, hG]

@[simp] theorem eps_apply (F : Task8.JordanConeAutWide) :
    eps F = detSign (F : Herm ≃ₗ[ℝ] Herm) := rfl

/-- `G_proper` viewed inside `G_wide`. -/
def properInWide : Subgroup Task8.JordanConeAutWide :=
  Task8.JordanConeAut.comap Task8.JordanConeAutWide.subtype

theorem mem_properInWide {F : Task8.JordanConeAutWide} :
    F ∈ properInWide ↔ (F : Herm ≃ₗ[ℝ] Herm) ∈ Task8.JordanConeAut := Iff.rfl

/-- **B2 (kernel).** `ker ε = G_proper`. -/
theorem eps_ker : eps.ker = properInWide := by
  ext F
  simp only [MonoidHom.mem_ker, eps_apply, mem_properInWide]
  constructor
  · intro h
    exact ⟨F.2, detSign_eq_one_iff.1 h⟩
  · intro h
    exact detSign_eq_one_iff.2 h.2

instance properInWide_normal : properInWide.Normal := by
  rw [← eps_ker]
  infer_instance

/-- **B2 (surjectivity).**  The `Y`-reflection is an intrinsic norm-and-cone automorphism of
determinant `-1`; together with the identity this shows `ε` is onto `C₂`. -/
theorem eps_surjective : Function.Surjective eps := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, eps.map_one⟩
  · refine ⟨⟨Task8.reflY, Task8.reflY_mem_wide⟩, ?_⟩
    show detSign Task8.reflY = -1
    unfold detSign
    rw [ite_eq_right]
    rw [Task8.reflY_det]
    norm_num

/-- **B2 (main).** `G_wide / G_proper ≅ C₂` (realized as `ℤˣ`). -/
def wideQuotientEquivC2 : (Task8.JordanConeAutWide ⧸ properInWide) ≃* ℤˣ :=
  (QuotientGroup.quotientMulEquivOfEq eps_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective eps eps_surjective)

/-- `C₂` really has two elements. -/
theorem card_wideQuotient : Nat.card (Task8.JordanConeAutWide ⧸ properInWide) = 2 := by
  rw [Nat.card_congr wideQuotientEquivC2.toEquiv]
  simp

/-- **B3 (coset decomposition).**  Every wide element is either proper, or the product of the
`Y`-reflection with a proper element.  This is the concrete form of the `C₂` quotient and of
the classification of orientation as a discrete component selection. -/
theorem wide_eq_proper_union_refl {F : Herm ≃ₗ[ℝ] Herm} (hF : F ∈ Task8.JordanConeAutWide) :
    F ∈ Task8.JordanConeAut ∨ (Task8.reflY * F) ∈ Task8.JordanConeAut := by
  rcases det_eq_one_or_neg_one_of_wide hF with h | h
  · exact Or.inl ⟨hF, h⟩
  · refine Or.inr ⟨Task8.JordanConeAutWide.mul_mem Task8.reflY_mem_wide hF, ?_⟩
    rw [det_mul, Task8.reflY_det, h]
    norm_num

/-- **B3.**  The reflection is a genuine wide element outside the proper subgroup: the two
cosets are distinct, so the quotient is not trivial. -/
theorem refl_not_proper : Task8.reflY ∈ Task8.JordanConeAutWide ∧
    Task8.reflY ∉ Task8.JordanConeAut :=
  ⟨Task8.reflY_mem_wide, Task8.reflY_not_mem⟩

end Task9
