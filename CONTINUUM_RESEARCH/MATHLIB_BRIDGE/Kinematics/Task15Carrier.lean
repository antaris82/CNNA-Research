import Kinematics.CompatibilityImports
import Kinematics.Task10Causal
import Kinematics.Task11Topology
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Task 15, Stage 0 : audit of the three candidate primitive inputs

This module adds **no new datum**.  Every statement below is either an instance found by
type-class inference from the *already existing* carrier `𝒮 = Task9.Spin = ℝ × (Fin 3 → ℝ)`,
or a one-line consequence of the frozen Task-9/Task-10/Task-11 definitions.

The three statements audited are the ones usually taken as primitive when a local
relativistic field theory is set up.

* **A. dimension `1 + 3`.**  Already closed in the frozen baseline as
  `Task11.finrank_carrier : finrank ℝ 𝒮 = 4`.  Here we only record the *provenance* of the
  number: `finrank_carrier_split` exhibits `4 = 1 + 3` with the `3` being the dimension of
  the inherited Euclidean datum `V = ℝ³` of Task 9.  Status: `DERIVED`, not postulated.
* **B. differentiable manifold.**  Already closed in the frozen baseline as
  `Task11.carrier_isManifold`.  New here: the canonical triviality of the tangent bundle
  (`tangentSpace_eq`, `tangentBundle_trivial`) and the cotangent dimension
  (`finrank_covec`).  Status: `CANONICAL_INSTANCE`.
* **C. causality.**  The causal order is *literally* the Task-10 definition
  `x ≼ y ↔ y - x ∈ 𝒞` (`causal_le_iff`); no causal axiom is added anywhere below.
  Status: `DERIVED`.

The final section records the **absence of a scale**: every dilation `x ↦ l • x` with `0 ≤ l`
preserves the cone and the causal order, while rescaling the quadratic form by `l ^ 2`.  This
is the exact obstruction used later for mass / coupling provenance.
-/

noncomputable section

namespace Task15

open Task9 Task10
open scoped Manifold

/-! ## A. Dimension -/

/-- The inherited Euclidean datum is three-dimensional. -/
theorem finrank_spatial : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp

/-- The `1 + 3` splitting: the carrier's dimension is one (the Jordan unit / trace direction)
plus the dimension of the inherited Euclidean datum.  The `4` is *computed*, not postulated;
`Task11.finrank_carrier` is the frozen statement being decomposed here. -/
theorem finrank_carrier_split :
    Module.finrank ℝ Spin = 1 + Module.finrank ℝ (Fin 3 → ℝ) := by
  rw [Task11.finrank_carrier, finrank_spatial]

/-! ## B. Smooth structure -/

/-- Re-export of the frozen statement: the carrier is canonically a smooth manifold modelled
on itself, by inference from the existing normed-space structure. -/
theorem carrier_isManifold : IsManifold 𝓘(ℝ, Spin) ⊤ Spin := Task11.carrier_isManifold

/-- The tangent space at every point *is* the carrier, definitionally. -/
theorem tangentSpace_eq (x : Spin) : TangentSpace 𝓘(ℝ, Spin) x = Spin := rfl

/-- The tangent bundle of the carrier is canonically trivial: `T𝒮 ≃ 𝒮 × 𝒮`. -/
def tangentBundle_trivial : TangentBundle 𝓘(ℝ, Spin) Spin ≃ₜ ModelProd Spin Spin :=
  tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Spin)

/-- The cotangent space: the (automatically continuous) real dual of the carrier. -/
abbrev Covec : Type := Spin →L[ℝ] ℝ

/-- The cotangent space has the same dimension as the carrier, so the cotangent bundle
`T*𝒮 ≃ 𝒮 × 𝒮*` is again canonically trivial. -/
theorem finrank_covec : Module.finrank ℝ Covec = 4 := by
  rw [(LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Spin) (F' := ℝ)).finrank_eq.symm,
    Module.finrank_linearMap, Task11.finrank_carrier]
  simp

/-! ## C. Causality -/

/-- **C.** The causal order is *definitionally* the cone relation; no causal axiom is added. -/
theorem causal_le_iff (x y : Spin) : CLe x y ↔ y - x ∈ ConeS := Iff.rfl

/-- The chronological relation likewise. -/
theorem causal_lt_iff (x y : Spin) : CLt x y ↔ y - x ∈ IntFuture := Iff.rfl

/-! ## D. Absence of an intrinsic scale -/

@[simp] theorem NS_smul (l : ℝ) (x : Spin) : NS (l • x) = l ^ 2 * NS x := by
  simp only [NS_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sip_smul_self]
  ring

/-- Positive dilations preserve the square cone. -/
theorem cone_smul {l : ℝ} (hl : 0 ≤ l) {x : Spin} (hx : x ∈ ConeS) : l • x ∈ ConeS := by
  rw [mem_coneS_iff] at hx ⊢
  refine ⟨by simpa using mul_nonneg hl hx.1, ?_⟩
  rw [NS_smul]
  exact mul_nonneg (sq_nonneg l) hx.2

/-- Positive dilations preserve the causal order. -/
theorem causal_smul {l : ℝ} (hl : 0 ≤ l) {x y : Spin} (h : CLe x y) : CLe (l • x) (l • y) := by
  have hs : l • y - l • x = l • (y - x) := by rw [smul_sub]
  rw [causal_le_iff, hs]
  exact cone_smul hl h

/-- **No intrinsic scale.**  A dilation with `l ^ 2 ≠ 1` preserves the cone and the causal
order but changes the quadratic form; hence the kinematic data of the frozen baseline single
out no length, mass or coupling scale. -/
theorem dilation_changes_norm {l : ℝ} (hl : l ^ 2 ≠ 1) : NS (l • sOne) ≠ NS sOne := by
  have h1 : NS sOne = 1 := by simp [NS_def, sOne, sip]
  rw [NS_smul, h1]
  simpa using hl

end Task15
