import Kinematics.CompatibilityImports
import Kinematics.Task15Forms
import Kinematics.Task10Hodge

/-!
# Task 15, Stage II : transporting the algebraic Hodge operator to differential 2-forms

The frozen baseline contains the algebraic Hodge operator `Task10.hodgeStar : Λ²𝒮 → Λ²𝒮`,
determined by the polarized Lorentz form `B` together with the orientation datum `volS`
(Task-10 branch F).  Stage II transports it to *alternating 2-forms*, i.e. to `Λ²𝒮*`, using
only the musical identification supplied by `B`.

**No new Hodge star is defined from a standard Minkowski matrix.**  The chain is

```
B  ↝  B♭ : 𝒮 → 𝒮*            (`Bflat`, injective by nondegeneracy, hence an isomorphism)
   ↝  mus : Λ²𝒮 ≃ Λ²𝒮*       (`mus`, `musEquiv`)
   ↝  ⋆_form := mus ∘ ⋆ ∘ mus⁻¹  (`starForm`)
```

and the required comparison statement is `starForm_mus`:
`⋆_form (mus β) = mus (⋆ β)` — proved, not assumed.

Orientation dependence is preserved verbatim: `starForm_opposite_orientation` shows that
replacing `⋆` by `-⋆` (the opposite orientation, Task-10 `hodgeStar_opposite_orientation`)
replaces `⋆_form` by `-⋆_form`.
-/

noncomputable section

namespace Task15

open Task9 Task10

/-! ## The musical map `B♭` -/

/-- `B♭ x = B(x, ·)` as a linear functional. -/
def BflatL (x : Spin) : Spin →ₗ[ℝ] ℝ where
  toFun := fun u => BS x u
  map_add' := BS_add_right x
  map_smul' := fun r u => by simpa using BS_smul_right r x u

/-- `B♭ x = B(x, ·)`, automatically continuous since `𝒮` is finite-dimensional. -/
def Bflat (x : Spin) : Spin →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (BflatL x)

@[simp] theorem Bflat_apply (x u : Spin) : Bflat x u = BS x u := rfl

/-- `B♭` is linear in `x`. -/
def BflatLin : Spin →ₗ[ℝ] (Spin →L[ℝ] ℝ) where
  toFun := Bflat
  map_add' := by intro x y; exact ContinuousLinearMap.ext fun u => by simp [BS_add_left]
  map_smul' := by intro r x; exact ContinuousLinearMap.ext fun u => by simp [BS_smul_left]

theorem BflatLin_injective : Function.Injective BflatLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine BS_nondegenerate fun y => ?_
  have hy := congrArg (fun f : Spin →L[ℝ] ℝ => f y) hx
  simpa [BflatLin] using hy

/-- **Musical isomorphism.**  `B♭ : 𝒮 → 𝒮*` is injective (nondegeneracy of `B`) and both
spaces are four-dimensional, so it is an isomorphism.  This is the only way `B` is used in
the transport below. -/
def musicalEquiv : Spin ≃ₗ[ℝ] (Spin →L[ℝ] ℝ) :=
  LinearEquiv.ofBijective BflatLin ⟨BflatLin_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Task11.finrank_carrier, finrank_covec])).1 BflatLin_injective⟩

/-! ## From bivectors to alternating 2-forms -/

/-- The alternating 2-form `B♭x ∧ B♭y`. -/
def musAlt2 (x y : Spin) : Spin [⋀^Fin 2]→L[ℝ] ℝ where
  toFun m := Bflat x (m 0) * Bflat y (m 1) - Bflat x (m 1) * Bflat y (m 0)
  map_update_add' := by
    intro _ m i p q
    fin_cases i <;> simp [Function.update, BS_add_right] <;> ring
  map_update_smul' := by
    intro _ m i r p
    fin_cases i <;> simp [Function.update] <;> ring
  cont := by
    apply Continuous.sub <;> apply Continuous.mul <;>
      exact ((Bflat _).continuous.comp (continuous_apply _))
  map_eq_zero_of_eq' := by
    intro m i j hij hne
    fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem musAlt2_apply (x y : Spin) (m : Fin 2 → Spin) :
    musAlt2 x y m = BS x (m 0) * BS y (m 1) - BS x (m 1) * BS y (m 0) := rfl

/-- The underlying alternating map of the musical transport. -/
def musA : Spin [⋀^Fin 2]→ₗ[ℝ] (Spin [⋀^Fin 2]→L[ℝ] ℝ) where
  toFun m := musAlt2 (m 0) (m 1)
  map_update_add' := by
    intro _ m i p q
    ext u
    fin_cases i <;> simp [Function.update, BS_add_left] <;> ring
  map_update_smul' := by
    intro _ m i r p
    ext u
    fin_cases i <;> simp [Function.update, BS_smul_left] <;> ring
  map_eq_zero_of_eq' := by
    intro m i j hij hne
    ext u
    fin_cases i <;> fin_cases j <;> simp_all <;> ring

/-- **The musical transport `Λ²𝒮 → Λ²𝒮*`.** -/
def mus : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (Spin [⋀^Fin 2]→L[ℝ] ℝ) :=
  exteriorPower.alternatingMapLinearEquiv musA

@[simp] theorem mus_wedge (x y : Spin) : mus (wedge x y) = musAlt2 x y := by
  rw [mus, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-! ## `mus` is an isomorphism -/

/-- The dual pairing of an alternating 2-form with `Λ²𝒮`. -/
def toDual (psi : Spin [⋀^Fin 2]→L[ℝ] ℝ) : (⋀[ℝ]^2 Spin) →ₗ[ℝ] ℝ :=
  exteriorPower.alternatingMapLinearEquiv psi.toAlternatingMap

@[simp] theorem toDual_wedge (psi : Spin [⋀^Fin 2]→L[ℝ] ℝ) (u v : Spin) :
    toDual psi (wedge u v) = psi ![u, v] := by
  rw [toDual, wedge, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem toDual_injective : Function.Injective toDual := by
  intro psi phi h
  have h2 : psi.toAlternatingMap = phi.toAlternatingMap :=
    (exteriorPower.alternatingMapLinearEquiv (R := ℝ) (n := 2) (M := Spin) (N := ℝ)).injective h
  exact ContinuousAlternatingMap.toAlternatingMap_injective h2

/-- Two alternating 2-forms agreeing on the six frame pairs are equal. -/
theorem alt2_ext_frame {psi phi : Spin [⋀^Fin 2]→L[ℝ] ℝ}
    (h0 : psi ![sOne, bvec 0] = phi ![sOne, bvec 0])
    (h1 : psi ![sOne, bvec 1] = phi ![sOne, bvec 1])
    (h2 : psi ![sOne, bvec 2] = phi ![sOne, bvec 2])
    (h3 : psi ![bvec 0, bvec 1] = phi ![bvec 0, bvec 1])
    (h4 : psi ![bvec 0, bvec 2] = phi ![bvec 0, bvec 2])
    (h5 : psi ![bvec 1, bvec 2] = phi ![bvec 1, bvec 2]) : psi = phi := by
  apply toDual_injective
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := zmap_surjective z
  rw [zmap_apply_eq]
  simp only [map_add, map_smul, map_neg, toDual_wedge, smul_eq_mul, h0, h1, h2, h3, h4, h5]

/-! ### Frame values -/

@[simp] theorem BS_one_one : BS sOne sOne = 1 := by simp [BS_eq, sOne, sip]
@[simp] theorem BS_one_bvec (i : Fin 3) : BS sOne (bvec i) = 0 := by
  fin_cases i <;> simp [BS_eq, sOne, bvec, evec, sip]
@[simp] theorem BS_bvec_one (i : Fin 3) : BS (bvec i) sOne = 0 := by
  rw [BS_symm]; simp
theorem BS_bvec_bvec (i j : Fin 3) : BS (bvec i) (bvec j) = if i = j then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [BS_eq, bvec, evec, sip]

/-- The expansion of `mus (zmap c)` in the frame basis of `Λ²𝒮`. -/
theorem mus_zmap (c : Fin 6 → ℝ) :
    mus (zmap c) = c 0 • (-(musAlt2 sOne (bvec 0))) + c 1 • (-(musAlt2 sOne (bvec 1)))
      + c 2 • (-(musAlt2 sOne (bvec 2))) + c 3 • musAlt2 (bvec 0) (bvec 1)
      + c 4 • musAlt2 (bvec 0) (bvec 2) + c 5 • musAlt2 (bvec 1) (bvec 2) := by
  rw [zmap_apply_eq]
  simp only [map_add, map_smul, map_neg, mus_wedge]

theorem mus_zmap_val_0 (c : Fin 6 → ℝ) : mus (zmap c) ![sOne, bvec 0] = c 0 := by
  rw [mus_zmap]; simp [BS_bvec_bvec]
theorem mus_zmap_val_1 (c : Fin 6 → ℝ) : mus (zmap c) ![sOne, bvec 1] = c 1 := by
  rw [mus_zmap]; simp [BS_bvec_bvec]
theorem mus_zmap_val_2 (c : Fin 6 → ℝ) : mus (zmap c) ![sOne, bvec 2] = c 2 := by
  rw [mus_zmap]; simp [BS_bvec_bvec]
theorem mus_zmap_val_3 (c : Fin 6 → ℝ) : mus (zmap c) ![bvec 0, bvec 1] = c 3 := by
  rw [mus_zmap]; simp [BS_bvec_bvec]
theorem mus_zmap_val_4 (c : Fin 6 → ℝ) : mus (zmap c) ![bvec 0, bvec 2] = c 4 := by
  rw [mus_zmap]; simp [BS_bvec_bvec]
theorem mus_zmap_val_5 (c : Fin 6 → ℝ) : mus (zmap c) ![bvec 1, bvec 2] = c 5 := by
  rw [mus_zmap]; simp [BS_bvec_bvec]

theorem mus_injective : Function.Injective mus := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨c, rfl⟩ := zmap_surjective z
  have hc : c = 0 := by
    funext i
    have e0 := mus_zmap_val_0 c
    have e1 := mus_zmap_val_1 c
    have e2 := mus_zmap_val_2 c
    have e3 := mus_zmap_val_3 c
    have e4 := mus_zmap_val_4 c
    have e5 := mus_zmap_val_5 c
    rw [hz] at e0 e1 e2 e3 e4 e5
    fin_cases i <;> simp [← e0, ← e1, ← e2, ← e3, ← e4, ← e5]
  rw [hc, map_zero]

/-- The six frame components of an alternating 2-form. -/
def frameCoord (psi : Spin [⋀^Fin 2]→L[ℝ] ℝ) : Fin 6 → ℝ :=
  ![psi ![sOne, bvec 0], psi ![sOne, bvec 1], psi ![sOne, bvec 2],
    psi ![bvec 0, bvec 1], psi ![bvec 0, bvec 2], psi ![bvec 1, bvec 2]]

theorem mus_surjective : Function.Surjective mus := by
  intro psi
  refine ⟨zmap (frameCoord psi), ?_⟩
  refine alt2_ext_frame ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [mus_zmap_val_0, mus_zmap_val_1, mus_zmap_val_2, mus_zmap_val_3, mus_zmap_val_4,
      mus_zmap_val_5, frameCoord]

/-- **`Λ²𝒮 ≅ Λ²𝒮*` through `B`.** -/
def musEquiv : (⋀[ℝ]^2 Spin) ≃ₗ[ℝ] (Spin [⋀^Fin 2]→L[ℝ] ℝ) :=
  LinearEquiv.ofBijective mus ⟨mus_injective, mus_surjective⟩

@[simp] theorem musEquiv_apply (z : ⋀[ℝ]^2 Spin) : musEquiv z = mus z := rfl

@[simp] theorem musEquiv_symm_mus (z : ⋀[ℝ]^2 Spin) : musEquiv.symm (mus z) = z :=
  musEquiv.symm_apply_apply z

/-! ## The pointwise Hodge operator on alternating 2-forms -/

/-- **Stage II main definition.**  The Hodge operator on alternating 2-forms, obtained from
the frozen algebraic `⋆` by musical transport.  Nothing else enters. -/
def starForm : (Spin [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (Spin [⋀^Fin 2]→L[ℝ] ℝ) :=
  (musEquiv.toLinearMap.comp hodgeStar).comp musEquiv.symm.toLinearMap

/-- **Stage II comparison theorem.**  The transported operator intertwines with the
algebraic one: `⋆_form ∘ mus = mus ∘ ⋆`. -/
theorem starForm_mus (z : ⋀[ℝ]^2 Spin) : starForm (mus z) = mus (hodgeStar z) := by
  simp [starForm]

/-- `⋆_form² = -1`, transported from `Task10.hodgeStar_star`. -/
theorem starForm_starForm (psi : Spin [⋀^Fin 2]→L[ℝ] ℝ) : starForm (starForm psi) = -psi := by
  obtain ⟨z, rfl⟩ := mus_surjective psi
  rw [starForm_mus, starForm_mus, hodgeStar_star, map_neg]

/-- **Orientation dependence is preserved.**  The opposite orientation (`⋆ ↦ -⋆`, Task-10
`hodgeStar_opposite_orientation`) transports to `⋆_form ↦ -⋆_form`. -/
theorem starForm_opposite_orientation (z : ⋀[ℝ]^2 Spin) :
    ((musEquiv.toLinearMap.comp (-hodgeStar)).comp musEquiv.symm.toLinearMap) (mus z)
      = -starForm (mus z) := by
  simp [starForm]

end Task15
