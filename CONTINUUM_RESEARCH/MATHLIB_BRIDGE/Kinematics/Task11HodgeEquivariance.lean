import Kinematics.CompatibilityImports
import Kinematics.Task10Hodge
import Kinematics.Task11Coords

/-!
# Task 11, Phase III, obligations D1 and D2 : orientation dependence and `G_L`-equivariance
of the Hodge operator

## D1 — the exact orientation datum

`⋆` is determined by the pair `(B_𝒮, volS)` (Task 10, `hodgeStar_unique`).  Phase I already
identified `volS` with the coordinate determinant in the intrinsic frame
(`Task11.volS_eq_det`) and proved the transformation law
`volS ∘ L = det_ℝ(L) · volS` (`Task11.volS_comp_linear`).  Here the four candidate `ℤ₂`
data of the task statement are separated:

* an orientation of `𝒮` — this is exactly what `volS` fixes, and it is the *only* datum `⋆`
  depends on (`Task11.hodgeStar_neg_of_neg_vol`);
* an orientation of `V = ℝ³` — related to the previous one **through the intrinsic unit**
  `1_𝒮` by `Task11.volS_unit_slice`;
* the time orientation — *not* an independent choice here: the Task-9 square cone `𝒞`
  already selects it, and `Task11.timeRefl_not_cone_preserving` shows that the reflection
  which changes it is excluded by cone preservation while preserving `N`;
* the proper/improper component — a consequence of the previous ones through
  `det = ±1` (`Task11.det_sq_of_NS_preserving`).

These implications are proved; the four `ℤ₂`'s are **not** identified merely because each
has two elements.

## D2 — equivariance (mandatory Task-11 theorem)

`Task11.hodge_equivariant` : for every `L ∈ G_L` (`B`-preserving, cone-preserving,
`det = 1`),  `Λ²L ∘ ⋆ = ⋆ ∘ Λ²L`.

`Task11.hodge_anti_equivariant` : for every `B`-preserving `R` with `det R = -1`,
`Λ²R ∘ ⋆ = -(⋆ ∘ Λ²R)`.

Both are proved intrinsically, from preservation of `B` and the determinant behaviour of
the volume form — never by transporting to standard Lorentz matrices.  Falsification tests
**K4** and **K5** are thereby answered: proper orientation preservation is exactly the extra
condition, and every orientation-reversing `B`-isometry flips the sign.
-/

noncomputable section

namespace Task11

open Task9 Task10

/-! ## Extensionality on the exterior square -/

/-- A linear map out of `Λ²𝒮` is determined by its values on decomposable bivectors. -/
theorem ext_bivector {M : Type*} [AddCommGroup M] [Module ℝ M]
    {f g : (⋀[ℝ]^2 Spin) →ₗ[ℝ] M} (h : ∀ x y : Spin, f (wedge x y) = g (wedge x y)) :
    f = g := by
  apply LinearMap.ext
  intro z
  obtain ⟨c, rfl⟩ := zmap_surjective z
  rw [zmap_apply_eq]
  simp only [map_add, map_smul, map_neg, h]

/-! ## The induced action on bivectors -/

/-- The induced map `Λ²L` on the exterior square. -/
def wedgeMap (L : Spin →ₗ[ℝ] Spin) : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) :=
  exteriorPower.map 2 L

@[simp] theorem wedgeMap_wedge (L : Spin →ₗ[ℝ] Spin) (x y : Spin) :
    wedgeMap L (wedge x y) = wedge (L x) (L y) := by
  rw [wedgeMap, wedge, exteriorPower.map_apply_ιMulti, wedge]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem wedgeMap_comp (L K : Spin →ₗ[ℝ] Spin) :
    (wedgeMap L).comp (wedgeMap K) = wedgeMap (L.comp K) := by
  apply ext_bivector
  intro x y
  simp [wedgeMap_wedge]

theorem wedgeMap_id : wedgeMap (LinearMap.id : Spin →ₗ[ℝ] Spin) = LinearMap.id := by
  apply ext_bivector
  intro x y
  simp [wedgeMap_wedge]

/-- `Λ²L` for an invertible `L`, as a linear equivalence. -/
def wedgeMapEquiv (L : Spin ≃ₗ[ℝ] Spin) : (⋀[ℝ]^2 Spin) ≃ₗ[ℝ] (⋀[ℝ]^2 Spin) :=
  LinearEquiv.ofLinearMap (wedgeMap (L : Spin →ₗ[ℝ] Spin))
    (wedgeMap ((L.symm : Spin ≃ₗ[ℝ] Spin) : Spin →ₗ[ℝ] Spin))
    (by
      apply ext_bivector
      intro x y
      simp [wedgeMap_wedge])
    (by
      apply ext_bivector
      intro x y
      simp [wedgeMap_wedge])

@[simp] theorem wedgeMapEquiv_apply (L : Spin ≃ₗ[ℝ] Spin) (z : ⋀[ℝ]^2 Spin) :
    wedgeMapEquiv L z = wedgeMap (L : Spin →ₗ[ℝ] Spin) z := rfl

/-! ## D1 : the volume pairing under a linear map -/

/-- The volume pairing transforms by the determinant. -/
theorem volPair_wedgeMap (L : Spin →ₗ[ℝ] Spin) (u v : Spin) (z : ⋀[ℝ]^2 Spin) :
    volPair (L u) (L v) (wedgeMap L z) = LinearMap.det L * volPair u v z := by
  have h : (volPair (L u) (L v)).comp (wedgeMap L)
      = LinearMap.det L • volPair u v := by
    apply ext_bivector
    intro x y
    show volPair (L u) (L v) (wedgeMap L (wedge x y)) = _
    rw [wedgeMap_wedge, volPair_wedge]
    show volS (L u) (L v) (L x) (L y) = LinearMap.det L * volPair u v (wedge x y)
    rw [volPair_wedge, volS_comp_linear]
  have := congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] ℝ => T z) h
  simpa using this

/-- **D1.**  The unit slice of the volume form is the Euclidean volume of `V`: the
orientation of `𝒮` and the orientation of `V` are matched *through the intrinsic unit*
`1_𝒮`, not by an independent choice. -/
theorem volS_unit_slice (a b c : Fin 3 → ℝ) :
    volS sOne ((0 : ℝ), a) ((0 : ℝ), b) ((0 : ℝ), c)
      = a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0)
        + a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp [volS, sOne]

/-- **D1.**  Reversing the orientation of `𝒮` replaces `⋆` by `-⋆`, and this is the only
freedom: the operator characterised by the *opposite* volume form is exactly `-⋆`. -/
theorem hodgeStar_neg_of_neg_vol (T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin))
    (hT : ∀ u v x y : Spin, -volPair u v (T (wedge x y)) = -BS (Kend x y u) v) :
    T = -hodgeStar := by
  have h : -T = hodgeStar := by
    refine hodgeStar_unique (-T) ?_
    intro u v x y
    have := hT u v x y
    simpa using this
  rw [← h]
  exact (neg_neg T).symm

/-! ## D1 : the time reflection is excluded by the cone, not by an extra choice -/

/-- The time reflection of the carrier. -/
def timeRefl : Spin ≃ₗ[ℝ] Spin where
  toFun x := (-x.1, x.2)
  map_add' x y := by apply Prod.ext <;> simp [add_comm]
  map_smul' r x := by apply Prod.ext <;> simp
  invFun x := (-x.1, x.2)
  left_inv x := by apply Prod.ext <;> simp
  right_inv x := by apply Prod.ext <;> simp

theorem timeRefl_NS (x : Spin) : NS (timeRefl x) = NS x := by
  show (-x.1) ^ 2 - sip x.2 x.2 = x.1 ^ 2 - sip x.2 x.2
  ring

/-- **D1 (time orientation is not an independent datum).**  The time reflection preserves
the intrinsic norm but does *not* preserve the square cone; the cone `𝒞` inherited from
Task 9 already fixes the time orientation. -/
theorem timeRefl_not_cone_preserving :
    (∀ x : Spin, NS (timeRefl x) = NS x) ∧ ¬ (∀ x : Spin, x ∈ ConeS ↔ timeRefl x ∈ ConeS) := by
  refine ⟨timeRefl_NS, fun h => ?_⟩
  have h1 : sOne ∈ ConeS := one_mem_coneS
  have h2 : timeRefl sOne ∈ ConeS := (h sOne).1 h1
  have h3 : (0:ℝ) ≤ (timeRefl sOne).1 := coneS_fst_nonneg h2
  have : (timeRefl sOne).1 = -1 := rfl
  rw [this] at h3
  linarith

/-- The time reflection is orientation reversing on `𝒮`. -/
theorem matOf_timeRefl :
    matOf (timeRefl : Spin →ₗ[ℝ] Spin)
      = Matrix.of ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOf_entry, uncoordFun, coordFun, timeRefl]

theorem timeRefl_det : LinearMap.det (timeRefl : Spin →ₗ[ℝ] Spin) = -1 := by
  rw [← det_matOf, matOf_timeRefl]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-! ## D2 : equivariance -/

/-- **D2 (main, mandatory).**  The Hodge operator commutes with the induced action of every
proper `B`-preserving automorphism; in particular with all of `G_L`.  Proved from
`B`-preservation and `det L = 1` only. -/
theorem hodge_equivariant_of_BS {L : Spin ≃ₗ[ℝ] Spin}
    (hB : ∀ x y, BS (L x) (L y) = BS x y)
    (hdet : LinearMap.det (L : Spin →ₗ[ℝ] Spin) = 1) :
    hodgeStar.comp (wedgeMap (L : Spin →ₗ[ℝ] Spin))
      = (wedgeMap (L : Spin →ₗ[ℝ] Spin)).comp hodgeStar := by
  set Lam := wedgeMapEquiv L with hLam
  have key : ((Lam.symm : (⋀[ℝ]^2 Spin) ≃ₗ[ℝ] (⋀[ℝ]^2 Spin)) :
      (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin)).comp
        (hodgeStar.comp ((Lam : (⋀[ℝ]^2 Spin) ≃ₗ[ℝ] (⋀[ℝ]^2 Spin)) :
          (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin))) = hodgeStar := by
    refine hodgeStar_unique _ ?_
    intro u v x y
    show volPair u v (Lam.symm (hodgeStar (Lam (wedge x y)))) = _
    have hinv : ∀ w : ⋀[ℝ]^2 Spin, volPair u v (Lam.symm w) = volPair (L u) (L v) w := by
      intro w
      have := volPair_wedgeMap (L : Spin →ₗ[ℝ] Spin) u v (Lam.symm w)
      rw [hdet, one_mul] at this
      have hw : wedgeMap (L : Spin →ₗ[ℝ] Spin) (Lam.symm w) = w := by
        show Lam (Lam.symm w) = w
        exact Lam.apply_symm_apply w
      rw [hw] at this
      exact this.symm
    rw [hinv]
    have hLw : Lam (wedge x y) = wedge (L x) (L y) := by
      show wedgeMap (L : Spin →ₗ[ℝ] Spin) (wedge x y) = _
      rw [wedgeMap_wedge]
      rfl
    rw [hLw, hodgeStar_char, inducedForm_eq, inducedForm_eq, hB, hB, hB, hB]
  apply LinearMap.ext
  intro z
  have h2 : Lam.symm (hodgeStar (Lam z)) = hodgeStar z :=
    congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) => T z) key
  have h3 := congrArg (fun w : ⋀[ℝ]^2 Spin => Lam w) h2
  simp only [LinearEquiv.apply_symm_apply] at h3
  exact h3

/-- **D2 (main, mandatory).**  `Λ²L ∘ ⋆ = ⋆ ∘ Λ²L` for every `L ∈ G_L`. -/
theorem hodge_equivariant {L : Spin ≃ₗ[ℝ] Spin} (hL : L ∈ GLor) :
    (wedgeMap (L : Spin →ₗ[ℝ] Spin)).comp hodgeStar
      = hodgeStar.comp (wedgeMap (L : Spin →ₗ[ℝ] Spin)) :=
  (hodge_equivariant_of_BS (GLor_BS hL) hL.2).symm

/-- **D2 / K5 (orientation reversal).**  A `B`-preserving automorphism with `det = -1`
anticommutes with `⋆`. -/
theorem hodge_anti_equivariant {R : Spin ≃ₗ[ℝ] Spin}
    (hB : ∀ x y, BS (R x) (R y) = BS x y)
    (hdet : LinearMap.det (R : Spin →ₗ[ℝ] Spin) = -1) :
    hodgeStar.comp (wedgeMap (R : Spin →ₗ[ℝ] Spin))
      = -((wedgeMap (R : Spin →ₗ[ℝ] Spin)).comp hodgeStar) := by
  set Lam := wedgeMapEquiv R with hLam
  have key : ((Lam.symm : (⋀[ℝ]^2 Spin) ≃ₗ[ℝ] (⋀[ℝ]^2 Spin)) :
      (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin)).comp
        (hodgeStar.comp ((Lam : (⋀[ℝ]^2 Spin) ≃ₗ[ℝ] (⋀[ℝ]^2 Spin)) :
          (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin))) = -hodgeStar := by
    refine hodgeStar_neg_of_neg_vol _ ?_
    intro u v x y
    show -volPair u v (Lam.symm (hodgeStar (Lam (wedge x y)))) = _
    have hinv : ∀ w : ⋀[ℝ]^2 Spin, volPair u v (Lam.symm w) = -volPair (R u) (R v) w := by
      intro w
      have := volPair_wedgeMap (R : Spin →ₗ[ℝ] Spin) u v (Lam.symm w)
      rw [hdet] at this
      have hw : wedgeMap (R : Spin →ₗ[ℝ] Spin) (Lam.symm w) = w := by
        show Lam (Lam.symm w) = w
        exact Lam.apply_symm_apply w
      rw [hw] at this
      simp only [LinearEquiv.coe_coe] at this
      linarith
    rw [hinv]
    have hLw : Lam (wedge x y) = wedge (R x) (R y) := by
      show wedgeMap (R : Spin →ₗ[ℝ] Spin) (wedge x y) = _
      rw [wedgeMap_wedge]
      rfl
    rw [hLw]
    have := hodgeStar_char (R u) (R v) (R x) (R y)
    rw [this, inducedForm_eq, inducedForm_eq, hB, hB, hB, hB]
    ring
  apply LinearMap.ext
  intro z
  have h2 : Lam.symm (hodgeStar (Lam z)) = -(hodgeStar z) :=
    congrArg (fun T : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin) => T z) key
  have h3 := congrArg (fun w : ⋀[ℝ]^2 Spin => Lam w) h2
  simp only [LinearEquiv.apply_symm_apply] at h3
  have hneg : Lam (-(hodgeStar z)) = -(Lam (hodgeStar z)) :=
    (Lam : (⋀[ℝ]^2 Spin) →ₗ[ℝ] (⋀[ℝ]^2 Spin)).map_neg (hodgeStar z)
  rw [hneg] at h3
  exact h3

/-- **K4 (exact condition).**  Equivariance needs *both* `B`-preservation and orientation
preservation: the spatial reflection preserves `B` but anticommutes with `⋆`, so
`B`-preservation alone is not sufficient. -/
theorem hodge_equivariance_needs_orientation :
    ∃ R : Spin ≃ₗ[ℝ] Spin, (∀ x y, BS (R x) (R y) = BS x y) ∧
      hodgeStar.comp (wedgeMap (R : Spin →ₗ[ℝ] Spin))
        = -((wedgeMap (R : Spin →ₗ[ℝ] Spin)).comp hodgeStar) := by
  refine ⟨timeRefl, ?_, hodge_anti_equivariant ?_ timeRefl_det⟩
  · exact BS_of_NS_preserving (F := (timeRefl : Spin →ₗ[ℝ] Spin)) timeRefl_NS
  · exact BS_of_NS_preserving (F := (timeRefl : Spin →ₗ[ℝ] Spin)) timeRefl_NS

end Task11
