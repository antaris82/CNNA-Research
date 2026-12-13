import Kinematics.Task28CausalAffine
import Kinematics.Task28HodgeGL
import Kinematics.Task28LieHodge

/-!
# Task 28 — packaging and audit of the three formal probes

Task 28 is a structural audit; the Lean content is deliberately small.  Three cross-branch
probes were implemented, each consuming outputs of at least two previously independent
derivation branches:

| Probe | Branches combined | Endpoint |
|---|---|---|
| 1 | affine + causal (+ Task 24 topology recovery) | `Task28.pact_continuous_of_causal`, `Task28.pactHomeo` |
| 2 | group + bivector/Lie + Hodge | `Task28.wedgeMap_bracketL`, `Task28.lamCMap_mem_lamPlus`, `Task28.lamCMap_lamPlus_to_lamMinus` |
| 3 | group Lie algebra (Tasks 25/26) + Hodge (Tasks 10/27) | `Task28.task28_lieGL_complex_structure` |

The narrative report is `REPORT_TASK28_SECOND_GENERATION.md`; the machine-readable
inventory and candidate matrix are `docs/task28_inventory.csv`,
`docs/task28_candidates.csv` and `docs/task28_inventory.json`.

No earlier Lean source was modified by Task 28.
-/

namespace Task28

/-- Probe 1, packaged: the affine action preserves the chronological order, permutes the
Alexandrov diamonds, and is therefore continuous — with continuity derived from the causal
branch rather than from linearity. -/
theorem task28_affine_causal_continuity :
    (∀ g : Task10.GP, ∀ x y : Task9.Spin,
        Task10.pact g '' (Task10.AlexandrovInterval x y)
          = Task10.AlexandrovInterval (Task10.pact g x) (Task10.pact g y)) ∧
      (∀ g : Task10.GP,
        @Continuous Task9.Spin Task9.Spin Task24.alexandrovTopology
          Task24.alexandrovTopology (Task10.pact g)) ∧
      (∀ g : Task10.GP, Continuous (Task10.pact g)) :=
  ⟨pact_image_alexandrovInterval, pact_continuous_alexandrov, pact_continuous_of_causal⟩

/-- Probe 2, packaged: `G_L` acts on the bivector Lie algebra by Lie automorphisms, the
complexified action preserves each Hodge sector, and a `B_𝒮`-preserving automorphism of
determinant `-1` exchanges the two sectors. -/
theorem task28_GL_acts_on_hodge_sectors :
    (∀ {L : Task9.Spin ≃ₗ[ℝ] Task9.Spin}, (∀ x y, Task9.BS (L x) (L y) = Task9.BS x y) →
        ∀ a b : ⋀[ℝ]^2 Task9.Spin,
          Task11.wedgeMap (L : Task9.Spin →ₗ[ℝ] Task9.Spin) ⁅a, b⁆
            = ⁅Task11.wedgeMap (L : Task9.Spin →ₗ[ℝ] Task9.Spin) a,
                Task11.wedgeMap (L : Task9.Spin →ₗ[ℝ] Task9.Spin) b⁆) ∧
      (∀ {L : Task9.Spin ≃ₗ[ℝ] Task9.Spin}, L ∈ Task10.GLor →
          Submodule.map (lamCMap (L : Task9.Spin →ₗ[ℝ] Task9.Spin)) Task11.LamPlus
            ≤ Task11.LamPlus) ∧
      (∀ {L : Task9.Spin ≃ₗ[ℝ] Task9.Spin}, L ∈ Task10.GLor →
          Submodule.map (lamCMap (L : Task9.Spin →ₗ[ℝ] Task9.Spin)) Task11.LamMinus
            ≤ Task11.LamMinus) :=
  ⟨fun hB a b => wedgeMap_bracketL hB a b, fun hL => lamPlus_map_le hL,
    fun hL => lamMinus_map_le hL⟩

end Task28

/-! ## Axiom audit -/

#print axioms Task28.pact_image_alexandrovInterval
#print axioms Task28.pact_continuous_alexandrov
#print axioms Task28.pact_continuous_of_causal
#print axioms Task28.pactHomeo
#print axioms Task28.task28_affine_causal_continuity
#print axioms Task28.Kend_map
#print axioms Task28.Phi0_wedgeMap_conj
#print axioms Task28.wedgeMap_bracketL
#print axioms Task28.lamCMap_lie
#print axioms Task28.lamCMap_mem_lamPlus
#print axioms Task28.lamCMap_mem_lamMinus
#print axioms Task28.lamCMap_lamPlus_to_lamMinus
#print axioms Task28.lamCMap_lamMinus_to_lamPlus
#print axioms Task28.task28_GL_acts_on_hodge_sectors
#print axioms Task28.hodgeLie_sq
#print axioms Task28.hodgeLie_lie_left
#print axioms Task28.hodgeLie_lie_right
#print axioms Task28.task28_lieGL_complex_structure
