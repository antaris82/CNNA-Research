import Kinematics.CompatibilityImports
import Kinematics.Task15Hodge2Form

/-!
# Task 15, Stage IX : the null / transverse branch

Independently of any field equation, this module inspects the massless sector already
contained in the frozen Lorentz geometry:

```
𝒩⁺ = { k | N(k) = 0, k ∈ 𝒞, k ≠ 0 }.
```

Results (all `DERIVED` from `B`, `N`, `𝒞`; no new datum):

* `nullFuture_nonempty` — `𝒩⁺` is nonempty.
* `nullFuture_smul` — `𝒩⁺` is a cone: positive rescalings stay inside, so the
  *projectivized* future-null directions are well defined as the orbit space of this
  scaling action.
* `nullFuture_GLor` — the intrinsic Lorentz group preserves `𝒩⁺`.
* `finrank_perp` — for `k ∈ 𝒩⁺` the `B`-orthogonal hyperplane `k^⊥` is three-dimensional.
* `line_le_perp` — a null vector lies in its own orthogonal hyperplane.
* `finrank_transverse` — **the transverse quotient `k^⊥ / ℝk` is two-dimensional.**

The last statement is the mathematical carrier usually associated with the two transverse
degrees of freedom of a massless mode.  *Nothing else is claimed*: no photon, no helicity
representation, no polarization vector.  What is still missing before such an
interpretation could even be stated is recorded in the Task-15 report (a little-group
action on the transverse quotient, a complexification with `±` eigensectors, and a solution
space of a field equation — the latter is exactly what Stage III showed to be additional
input).
-/

noncomputable section

namespace Task15

open Task9 Task10

/-- The future null cone with the origin removed. -/
def NullFuture : Set Spin := {k : Spin | NS k = 0 ∧ k ∈ ConeS ∧ k ≠ 0}

/-- An explicit future null vector. -/
theorem nullFuture_nonempty : (sOne + bvec 0) ∈ NullFuture := by
  refine ⟨?_, ?_, ?_⟩
  · simp [NS_def, sOne, bvec, evec, sip]
  · rw [mem_coneS_iff]
    constructor
    · simp [sOne, bvec]
    · simp [NS_def, sOne, bvec, evec, sip]
  · intro h
    have h1 : (sOne + bvec 0).1 = 0 := by rw [h]; rfl
    simp [sOne, bvec] at h1

/-- `𝒩⁺` is invariant under positive rescaling. -/
theorem nullFuture_smul {l : ℝ} (hl : 0 < l) {k : Spin} (hk : k ∈ NullFuture) :
    l • k ∈ NullFuture := by
  obtain ⟨h0, hc, hne⟩ := hk
  refine ⟨by rw [NS_smul, h0]; ring, cone_smul hl.le hc, ?_⟩
  intro h
  exact hne (by
    have := congrArg (fun y : Spin => l⁻¹ • y) h
    simpa [smul_smul, inv_mul_cancel₀ hl.ne'] using this)

/-- The intrinsic Lorentz group preserves `𝒩⁺`. -/
theorem nullFuture_GLor {F : Spin ≃ₗ[ℝ] Spin} (hF : F ∈ GLor) {k : Spin}
    (hk : k ∈ NullFuture) : F k ∈ NullFuture := by
  obtain ⟨h0, hc, hne⟩ := hk
  obtain ⟨⟨hN, hcone⟩, -⟩ := hF
  refine ⟨by rw [hN]; exact h0, (hcone k).1 hc, ?_⟩
  intro h
  exact hne (by simpa using congrArg (fun y => F.symm y) h)

/-! ## The transverse quotient -/

variable {k : Spin}

/-- `k^⊥`, the `B`-orthogonal hyperplane of `k`. -/
def perp (k : Spin) : Submodule ℝ Spin := LinearMap.ker (BflatL k)

theorem mem_perp_iff (k y : Spin) : y ∈ perp k ↔ BS k y = 0 := Iff.rfl

theorem BflatL_ne_zero (hk : k ≠ 0) : BflatL k ≠ 0 := by
  intro h
  refine hk (BS_nondegenerate fun y => ?_)
  have := congrArg (fun f : Spin →ₗ[ℝ] ℝ => f y) h
  simpa [BflatL] using this

/-- The orthogonal hyperplane of a nonzero vector is three-dimensional. -/
theorem finrank_perp (hk : k ≠ 0) : Module.finrank ℝ (perp k) = 3 := by
  have hrange : LinearMap.range (BflatL k) = ⊤ :=
    Module.Dual.range_eq_top_of_ne_zero (BflatL_ne_zero hk)
  have h := LinearMap.finrank_range_add_finrank_ker (BflatL k)
  rw [hrange] at h
  simp only [finrank_top, Module.finrank_self, Task11.finrank_carrier] at h
  rw [perp]
  omega

/-- A null vector lies in its own orthogonal hyperplane. -/
theorem line_le_perp (h0 : NS k = 0) : (ℝ ∙ k) ≤ perp k := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  show BS k k = 0
  rw [BS_self, h0]

/-- The transverse space of a null direction: `k^⊥ / ℝk`. -/
def transverse (k : Spin) : Type :=
  (perp k) ⧸ (Submodule.comap (perp k).subtype (ℝ ∙ k))

instance (k : Spin) : AddCommGroup (transverse k) := by
  unfold transverse; infer_instance

instance (k : Spin) : Module ℝ (transverse k) := by
  unfold transverse; infer_instance

/-- **Stage IX main statement.**  The transverse quotient of a future null direction is
two-dimensional. -/
theorem finrank_transverse (hk : k ∈ NullFuture) : Module.finrank ℝ (transverse k) = 2 := by
  obtain ⟨h0, -, hne⟩ := hk
  set P := perp k with hP
  set L : Submodule ℝ P := Submodule.comap P.subtype (ℝ ∙ k) with hL
  have hle : (ℝ ∙ k) ≤ P := line_le_perp h0
  have hLrank : Module.finrank ℝ L = 1 := by
    have e : L ≃ₗ[ℝ] (ℝ ∙ k) := Submodule.comapSubtypeEquivOfLe hle
    rw [e.finrank_eq, finrank_span_singleton hne]
  have hsum := Submodule.finrank_quotient_add_finrank L
  rw [finrank_perp hne] at hsum
  rw [hLrank] at hsum
  show Module.finrank ℝ (P ⧸ L) = 2
  omega

end Task15
