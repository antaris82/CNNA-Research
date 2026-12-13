import Kinematics.Task29ScaleProbe
import Kinematics.Task29ShellFormProbe
import Kinematics.Task29NijenhuisProbe
import Kinematics.Task29RepresentationProbe
import Kinematics.Task29ComplexStructureProbe

/-!
# Task 29 — packaging and axiom audit of the consistency-hardening probes

Task 29 is an audit of the cumulative development against the Task-28 synthesis.  Its Lean
content is deliberately minimal: five focused probes, each of which decides one disputed
point.  No pre-existing Lean source was modified.

| Probe | Module | Issue decided | Endpoint |
|---|---|---|---|
| 1 | `Task29ScaleProbe` | A (levels), B (scale) | `Task29.task29_scale_and_cone_levels` |
| 2 | `Task29ShellFormProbe` | C (`B` from `d_H`) | `Task29.task29_shell_distance_determines_BS` |
| 3 | `Task29NijenhuisProbe` | D (integrability) | `Task29.task29_nijenhuis_vanishes` |
| 4 | `Task29RepresentationProbe` | H (packaging) | `Task29.task29_sector_representations` |
| 5 | `Task29ComplexStructureProbe` | E / O11 | `Task29.task29_third_complex_structure` |

The narrative deliverable is `REPORT_TASK29_CONSISTENCY_AUDIT.md`.
-/

namespace Task29

/-- **Task 29, packaged audit endpoint.**  The five decided points, in one statement:

1. positive dilations are chronological automorphisms which rescale `B_𝒮`, so the
   chronological order determines neither the form nor any normalization;
2. the square cone is not determined by `(𝒮, N_𝒮)` alone, although it is by definition a
   function of the Jordan product;
3. the unit future shell spans the carrier, hence `d_H` determines `B_𝒮` among bilinear
   forms;
4. the algebraic Nijenhuis condition for the Task-28 complex structure on `Lie(G_L)` holds
   identically;
5. the `J² = −1` nonuniqueness of Task 16 is strictly larger than the tracked orientation
   `Z₂`. -/
theorem task29_audit_endpoints :
    (∃ l : ℝ, 0 < l ∧
        (∀ x y : Task9.Spin, Task10.CLt x y ↔ Task10.CLt (l • x) (l • y)) ∧
        ∃ x y : Task9.Spin, Task9.BS (l • x) (l • y) ≠ Task9.BS x y) ∧
      ((∀ x : Task9.Spin, Task9.NS (-x) = Task9.NS x) ∧
        Task9.sOne ∈ Task9.ConeS ∧ (-Task9.sOne) ∉ Task9.ConeS) ∧
      (Submodule.span ℝ Task10.Shell = ⊤) ∧
      (∀ b : Task9.Spin →ₗ[ℝ] Task9.Spin →ₗ[ℝ] ℝ,
        (∀ x ∈ Task10.Shell, ∀ y ∈ Task10.Shell,
            b x y = Real.cosh (Task21.shellSep x y)) → b = BSbil) ∧
      (∀ v w : GroupLieAlgebra Task25.IGL Task25.GLc,
        nijenhuis Task28.hodgeLie v w = 0) ∧
      (∃ J : (⋀[ℝ]^2 Task9.Spin) →ₗ[ℝ] (⋀[ℝ]^2 Task9.Spin),
        (∀ z, J (J z) = -z) ∧ J ≠ Task10.hodgeStar ∧ J ≠ -Task10.hodgeStar) :=
  ⟨order_does_not_determine_the_form, cone_not_determined_by_norm, span_shell_eq_top,
    BS_determined_by_shell_distance, hodgeLie_nijenhuis_zero, task29_third_complex_structure⟩

end Task29

/-! ## Axiom audit for the Task-29 endpoints -/

#print axioms Task29.task29_scale_and_cone_levels
#print axioms Task29.order_does_not_determine_the_form
#print axioms Task29.cone_not_determined_by_norm
#print axioms Task29.task29_shell_distance_determines_BS
#print axioms Task29.span_shell_eq_top
#print axioms Task29.BS_determined_by_shell_distance
#print axioms Task29.nijenhuis_eq_zero_of_centroid
#print axioms Task29.hodgeLie_nijenhuis_zero
#print axioms Task29.conj_independent_of_scaling
#print axioms Task29.task29_sector_representations
#print axioms Task29.repPlus
#print axioms Task29.repMinus
#print axioms Task29.task29_third_complex_structure
#print axioms Task29.task29_audit_endpoints
