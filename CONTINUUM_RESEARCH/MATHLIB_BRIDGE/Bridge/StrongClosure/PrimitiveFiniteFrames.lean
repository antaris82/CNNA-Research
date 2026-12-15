import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveFiniteFrames.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveFiniteFrames.
-- No import line was renamed; all other lines are unchanged.

open scoped InnerProductSpace

namespace CNNAComparison.PrimitiveClosure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def normalMirror (v : E) : E ≃ₗᵢ[ℝ] E :=
    (ℝ ∙ v)ᗮ.reflection

theorem normalMirror_fixes {v x : E} (h : inner ℝ v x = 0) : normalMirror v x = x :=
    Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)

theorem normalMirror_moves {v w : E} (hn : ‖v‖ = ‖w‖) (hvw : v ≠ w) :
    normalMirror (v - w) v = w := by
    have hz : (‖v - w‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvw))
    have hh : 2 * inner ℝ (v - w) v = ‖v - w‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
            real_inner_comm v w, hn]
        ring
    unfold normalMirror
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have hc : (2 : ℝ) * (inner ℝ (v - w) v / ‖v - w‖ ^ 2) = 1 := by
        rw [← mul_div_assoc, hh, div_self hz]
    rw [← Nat.cast_smul_eq_nsmul ℝ (2 : ℕ)]
    change -((2 : ℝ) • (inner ℝ (v - w) v / ‖v - w‖ ^ 2) • (v - w) - v) = w
    rw [smul_smul, hc, one_smul]
    abel

theorem spare_direction_finite_span (s : Finset E) (hinf : ¬FiniteDimensional ℝ E) :
    ∃ z : E, z ≠ 0 ∧ ∀ x ∈ s, inner ℝ z x = 0 := by
    let V := Submodule.span ℝ (↑s : Set E)
    have hV : V ≠ ⊤ := by
        intro he
        have hfinite : FiniteDimensional ℝ V := inferInstance
        have : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := he ▸ hfinite
        exact hinf (FiniteDimensional.of_injective
            (Submodule.topEquiv (R := ℝ) (M := E)).symm.toLinearMap
            (Submodule.topEquiv (R := ℝ) (M := E)).symm.injective)
    have hz : Vᗮ ≠ ⊥ := fun h => hV (Submodule.orthogonal_eq_bot_iff.mp h)
    obtain ⟨z, hzm, hzn⟩ := (Submodule.ne_bot_iff Vᗮ).mp hz
    refine ⟨z, hzn, fun x hx => ?_⟩
    exact (real_inner_comm x z).trans (hzm x (Submodule.subset_span hx))

theorem exact_probe_match_from_reflectionPairs
    (hinf : ¬FiniteDimensional ℝ E) (G : Subgroup (E ≃ₗᵢ[ℝ] E))
    (hG : ∀ a b : E, a ≠ 0 → b ≠ 0 → normalMirror a * normalMirror b ∈ G)
    (T : E →ₗᵢ[ℝ] E) (s : Finset E) :
    ∃ g : G, ∀ x ∈ s, g.1 x = T x := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun x hx => (Finset.notMem_empty x hx).elim⟩
    | @insert x s hn ih =>
      obtain ⟨g, hg⟩ := ih
      by_cases he : g.1 x = T x
      · exact ⟨g, by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact he
          · exact hg y hy⟩
      let S : Finset E := insert (g.1 x) (s.image fun y => g.1 y)
      obtain ⟨z, hzn, hz⟩ := spare_direction_finite_span S hinf
      let d := g.1 x - T x
      let p := normalMirror d * normalMirror z
      have hp : p ∈ G := hG d z (sub_ne_zero.mpr he) hzn
      refine ⟨⟨p * g.1, G.mul_mem hp g.2⟩, ?_⟩
      intro y hy
      change normalMirror d (normalMirror z (g.1 y)) = T y
      rcases Finset.mem_insert.mp hy with hxy | hy
      · subst y
        rw [normalMirror_fixes (hz _ (Finset.mem_insert_self _ _))]
        exact normalMirror_moves ((g.1.norm_map x).trans (T.norm_map x).symm) he
      · have hy' : g.1 y ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
        rw [normalMirror_fixes (hz _ hy'), normalMirror_fixes]
        · exact hg y hy
        · change inner ℝ (g.1 x - T x) (g.1 y) = 0
          rw [inner_sub_left, g.1.inner_map_map, hg y hy, T.inner_map_map, sub_self]

end CNNAComparison.PrimitiveClosure
