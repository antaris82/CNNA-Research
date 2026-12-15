import Bridge.StrongClosure.PrimitiveActualThreePlane
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveThreeGeneratorSpan.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveThreeGeneratorSpan.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "e" => fun o => p3daBinaryMode o []

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]

theorem expControlled_add (M : Submonoid (E →L[ℝ] E))
    (hM : IsClosed (M : Set (E →L[ℝ] E))) {X Y : E →L[ℝ] E}
    (hsX : star X = -X) (hsY : star Y = -Y)
    (hX : ExpControlled M X) (hY : ExpControlled M Y) : ExpControlled M (X + Y) := by
    have hny : ExpControlled M (-Y) := by
        intro t
        rw [smul_neg, ← neg_smul]
        exact hY _
    rw [← sub_neg_eq_add]
    apply expControlled_sub M hM hsX _ hX hny
    rw [star_neg, hsY]

theorem expControlled_three_wedge_combination
    (M : Submonoid (E →L[ℝ] E)) (hM : IsClosed (M : Set (E →L[ℝ] E)))
    (u v z : E) (h₁ : ExpControlled M (planeWedge u v))
    (h₂ : ExpControlled M (planeWedge u z)) (h₃ : ExpControlled M (planeWedge v z))
    (a b c : ℝ) :
    ExpControlled M (a • planeWedge u v + b • planeWedge u z + c • planeWedge v z) := by
    have hskew (x y : E) (r : ℝ) : star (r • planeWedge x y) = -(r • planeWedge x y) := by
        rw [star_smul, star_trivial, planeWedge_skew, smul_neg]
    have h₁₂ := expControlled_add M hM (hskew u v a) (hskew u z b)
        (expControlled_smul h₁ a) (expControlled_smul h₂ b)
    apply expControlled_add M hM _ (hskew v z c) h₁₂ (expControlled_smul h₃ c)
    rw [star_add, hskew, hskew, neg_add]

theorem actual_ternary_three_wedge_span {o : N} (ρ : CompatibleWords E o)
    (hd : DenseRange ρ.embed) :
    ∃ (v z : E), inner ℝ v v = 1 ∧ inner ℝ z z = 1 ∧
        inner ℝ (ρ.embed (e o)) v = 0 ∧ inner ℝ (ρ.embed (e o)) z = 0 ∧ inner ℝ v z = 0 ∧
        ∀ a b c : ℝ, ExpControlled (primitiveControlClosure ρ)
            (a • planeWedge (ρ.embed (e o)) v + b • planeWedge (ρ.embed (e o)) z
                + c • planeWedge v z) := by
    obtain ⟨v,z,hv,hz,huv,huz,hvz,h₁,h₂,h₃⟩ := actual_ternary_three_coordinate_controls ρ hd
    exact ⟨v,z,hv,hz,huv,huz,hvz,
        expControlled_three_wedge_combination (primitiveControlClosure ρ)
            (primitiveControlClosure_closed ρ) _ _ _ h₁ h₂ h₃⟩

end CNNAComparison.PrimitiveClosure
