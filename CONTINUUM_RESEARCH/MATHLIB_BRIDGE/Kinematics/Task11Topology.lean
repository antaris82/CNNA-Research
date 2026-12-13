import Kinematics.CompatibilityImports
import Kinematics.Task11Coords

/-!
# Task 11, Phase II, obligations C1 and C2 : topology and smooth structure are not new input

The concrete carrier is `𝒮 = Task9.Spin = ℝ × (Fin 3 → ℝ)`, a finite-dimensional real
vector space.  Both C1 (topology) and C2 (smooth structure) are answered by exhibiting the
**canonical instances Lean already attaches** to that type, together with the theorems that
make them canonical rather than arbitrary.  No topology parameter, no norm, no atlas and no
metric is added as a datum.

## C1 — status `CANONICAL_INSTANCE_ALREADY_AVAILABLE`

Exact typeclass dependency (each is found by instance synthesis, see the `example`s below):

* `TopologicalSpace 𝒮` — `instTopologicalSpaceProd` over `Real.instTopologicalSpace` and
  `Pi.topologicalSpace`;
* `NormedAddCommGroup 𝒮` — `Prod.normedAddCommGroup` over `Real.normedAddCommGroup` and
  `Pi.normedAddCommGroup`;
* `NormedSpace ℝ 𝒮` — `Prod.normedSpace`;
* `FiniteDimensional ℝ 𝒮` — `Module.Finite.prod`;
* `T2Space 𝒮`, `CompleteSpace 𝒮` — inherited.

Canonicity (not merely availability) is the content of
`Task11.linear_map_continuous` and `Task11.coordHomeomorph`: *every* real-linear map out of
`𝒮` is automatically continuous, hence the linear structure determines the topology
uniquely among Hausdorff topological-vector-space topologies, and the frame `coordEquiv` is
automatically a homeomorphism onto `ℝ⁴`.

## C2 — status `CANONICAL_INSTANCE_ALREADY_AVAILABLE`

* `ChartedSpace 𝒮 𝒮` — `chartedSpaceSelf`;
* `IsManifold (modelWithCornersSelf ℝ 𝒮) ⊤ 𝒮` — the canonical smooth structure of a normed
  space, found by instance synthesis.

No separate smooth atlas is introduced.  In particular no *new primitive* is required to
regard `𝒮 ≃ ℝ⁴` as a smooth manifold.
-/

noncomputable section

namespace Task11

open Task9 Task10

/-! ## C1 : the canonical topological instances -/

example : TopologicalSpace Spin := inferInstance
example : NormedAddCommGroup Spin := inferInstance
example : NormedSpace ℝ Spin := inferInstance
example : FiniteDimensional ℝ Spin := inferInstance
example : T2Space Spin := inferInstance
example : CompleteSpace Spin := inferInstance

/-- **C1 (canonicity).**  Every real-linear map out of the carrier is continuous for the
canonical topology.  Consequently the topology is *determined* by the finite-dimensional
real linear structure, not chosen. -/
theorem linear_map_continuous {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] (f : Spin →ₗ[ℝ] F) : Continuous f :=
  LinearMap.continuous_of_finiteDimensional f

/-- **C1.**  The intrinsic frame is automatically a homeomorphism `𝒮 ≃ₜ ℝ⁴`: the coordinate
identification is topological for free. -/
def coordHomeomorph : Spin ≃ₜ (Fin 4 → ℝ) :=
  (coordEquiv.toContinuousLinearEquiv).toHomeomorph

@[simp] theorem coordHomeomorph_apply (x : Spin) : coordHomeomorph x = coordFun x := rfl

/-- **C1.**  The carrier is four-dimensional, and this is what fixes the topological model. -/
theorem finrank_carrier : Module.finrank ℝ Spin = 4 := finrank_spin

/-! ## C2 : the canonical smooth structure -/

example : ChartedSpace Spin Spin := inferInstance
example : IsManifold (modelWithCornersSelf ℝ Spin) ⊤ Spin := inferInstance

/-- **C2.**  The carrier is a smooth manifold for the canonical structure of a
finite-dimensional real normed space; no atlas is supplied by hand. -/
theorem carrier_isManifold : IsManifold (modelWithCornersSelf ℝ Spin) ⊤ Spin := inferInstance

/-- **C2.**  The canonical smooth structure is compatible with the frame: `coordEquiv` is a
continuous linear equivalence, hence a diffeomorphism of the canonical structures. -/
theorem coordEquiv_continuous :
    Continuous (coordEquiv : Spin → (Fin 4 → ℝ)) ∧
    Continuous (coordEquiv.symm : (Fin 4 → ℝ) → Spin) :=
  ⟨coordHomeomorph.continuous, coordHomeomorph.symm.continuous⟩

end Task11
